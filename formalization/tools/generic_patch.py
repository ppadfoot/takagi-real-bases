#!/usr/bin/env python3
"""Generic replacements of tent-specific idioms in a Prof file."""
import sys,re
p=sys.argv[1]
s=open(p).read()
s=re.sub(r"\(measurable_of_countable \(f := fun k : ℤ => \(-1:ℝ\)\^k\)\)\.comp\s*\n?\s*\(Int\.measurable_floor\.comp \(measurable_const\.mul measurable_id\)\)","measurable_tentSlope",s)
s=s.replace("""    simp [tentSlope, norm_mul, norm_pow, norm_zpow]""","""    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (abs_tentSlope_le _)""")
s=re.sub(r"simp only \[tentSlope,\s*(\w+)\]", r"exact tentSlope_eq_of_half_index \1", s)
open(p,'w').write(s)
