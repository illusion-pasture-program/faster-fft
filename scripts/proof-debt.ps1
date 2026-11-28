# Proof-debt check: fails on sorry/admit/axiom/native_decide/bv_decide in the
# library, and on any non-standard axiom reported by `#print axioms`.
# Run from the repo root:  powershell -File scripts/proof-debt.ps1
$ErrorActionPreference = 'Stop'
$root = Split-Path -Parent $PSScriptRoot
Set-Location $root

$bad = Get-ChildItem -Recurse -Filter *.lean -Path FasterFft, FasterFft.lean |
  Select-String -Pattern '\b(sorry|admit|axiom|native_decide|bv_decide)\b' |
  Where-Object { $_.Line -notmatch '^\s*--' }
if ($bad) {
  $bad | ForEach-Object { Write-Host "$($_.Path):$($_.LineNumber): $($_.Line.Trim())" }
  Write-Host 'proof-debt: FAIL (debt tokens above)'
  exit 1
}

$out = & lake env lean scripts/AxiomCheck.lean 2>&1 | Out-String
Write-Host $out
if ($LASTEXITCODE -ne 0) { Write-Host 'proof-debt: FAIL (AxiomCheck did not compile)'; exit 1 }

$allowed = @('propext', 'Classical.choice', 'Quot.sound')
$found = [regex]::Matches($out, "depends on axioms: \[([^\]]*)\]") |
  ForEach-Object { $_.Groups[1].Value -split ',\s*' } | Where-Object { $_ }
$extra = $found | Where-Object { $allowed -notcontains $_.Trim() } | Sort-Object -Unique
if ($extra) { Write-Host "proof-debt: FAIL (non-standard axioms: $($extra -join ', '))"; exit 1 }
if ($out -match 'sorryAx') { Write-Host 'proof-debt: FAIL (sorryAx)'; exit 1 }
Write-Host 'proof-debt: OK'
