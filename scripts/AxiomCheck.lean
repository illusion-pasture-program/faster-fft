import FasterFft

-- One line per headline theorem. scripts/proof-debt.ps1 runs this file and
-- fails if any axiom other than propext, Classical.choice, Quot.sound appears.
#print axioms FasterFft.dft_zero
#print axioms FasterFft.Prog.run_sound
#print axioms FasterFft.aro23_computes
#print axioms FasterFft.h8half_computes
#print axioms FasterFft.h8half_correct
#print axioms FasterFft.RProg.run_sound
#print axioms FasterFft.dft64_of_ok
#print axioms FasterFft.fft64_cost
#print axioms FasterFft.fft64_ok
#print axioms FasterFft.fft64_correct
