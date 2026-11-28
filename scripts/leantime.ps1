# Run `lake env lean <file>` and report wall time and peak memory.
# Kills the process if it exceeds -MaxGB (default 24) so it cannot exhaust RAM.
param([string]$File, [double]$MaxGB = 24, [int]$MaxSec = 3600)
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$out = [System.IO.Path]::GetTempFileName()
$err = [System.IO.Path]::GetTempFileName()
$p = Start-Process -FilePath "lake" -ArgumentList @("env", "lean", $File) -NoNewWindow -PassThru `
  -RedirectStandardOutput $out -RedirectStandardError $err
$sw = [System.Diagnostics.Stopwatch]::StartNew(); $t0 = (Get-Date).AddSeconds(-2)
$peak = 0.0
$killed = $false
while (-not $p.HasExited) {
  Start-Sleep -Milliseconds 500
  $lean = Get-CimInstance Win32_Process -Filter "Name='lean.exe'" -ErrorAction SilentlyContinue | Where-Object { $_.CreationDate -ge $t0 }
  foreach ($l in $lean) {
    $gb = $l.WorkingSetSize / 1GB
    if ($gb -gt $peak) { $peak = $gb }
    if ($gb -gt $MaxGB -or $sw.Elapsed.TotalSeconds -gt $MaxSec) {
      Stop-Process -Id $l.ProcessId -Force
      $killed = $true
    }
  }
}
$sw.Stop()
Get-Content $out | Select-Object -First 30
Get-Content $err | Select-Object -First 30
"seconds={0:N1} peakGB={1:N2} killed={2} exit={3}" -f $sw.Elapsed.TotalSeconds, $peak, $killed, $p.ExitCode
Remove-Item $out, $err -ErrorAction SilentlyContinue
