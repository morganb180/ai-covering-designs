import CoveringC73

open CoveringC73 CoveringC73.Gen

-- Final theorems (first theorem, hand-formalized lower bound)
#check @coveringNumber_73_17_2
#check @isLeast_73_17_2
#print axioms coveringNumber_73_17_2
#print axioms isLeast_73_17_2

-- General framework
#check @not_covers_of_caseOK
#check @local_lemma
#check @accounting
#check @cert_sound
#check @dp_sound
#check @pairCheck_sound
#print axioms not_covers_of_caseOK
#print axioms local_lemma
#print axioms accounting
#print axioms cert_sound
#print axioms dp_sound
#print axioms mnRow_eq
#print axioms mxRow_eq
#print axioms deg_ge
#print axioms sum_eps
#print axioms card_NL_le
#print axioms exists_low
#print axioms wstar
#print axioms pairCheck_sound
#print axioms coveringNumber_eq_of
#print axioms isLeast_of
#print axioms covers_exists
#print axioms Covers.mono
#print axioms lt_coveringNumber_of_not_covers

-- Thirteen exact values (generic checker + kernel-checked witnesses)
#check @coveringNumber_73_17_2_eq_gen
#check @isLeast_73_17_2_gen
#check @coveringNumber_36_10_2_eq
#check @isLeast_36_10_2
#check @coveringNumber_46_13_2_eq
#check @isLeast_46_13_2
#check @coveringNumber_52_14_2_eq
#check @isLeast_52_14_2
#check @coveringNumber_56_15_2_eq
#check @isLeast_56_15_2
#check @coveringNumber_66_18_2_eq
#check @isLeast_66_18_2
#check @coveringNumber_69_19_2_eq
#check @isLeast_69_19_2
#check @coveringNumber_80_22_2_eq
#check @isLeast_80_22_2
#check @coveringNumber_67_18_2_eq
#check @isLeast_67_18_2
#check @coveringNumber_70_15_2_eq
#check @isLeast_70_15_2
#check @coveringNumber_73_13_2_eq
#check @isLeast_73_13_2
#check @coveringNumber_62_17_2_eq
#check @isLeast_62_17_2
#check @coveringNumber_65_14_2_eq
#check @isLeast_65_14_2
#check @coveringNumber_48_13_2_eq
#check @isLeast_48_13_2
#print axioms coveringNumber_73_17_2_eq_gen
#print axioms isLeast_73_17_2_gen
#print axioms coveringNumber_36_10_2_eq
#print axioms isLeast_36_10_2
#print axioms coveringNumber_46_13_2_eq
#print axioms isLeast_46_13_2
#print axioms coveringNumber_52_14_2_eq
#print axioms isLeast_52_14_2
#print axioms coveringNumber_56_15_2_eq
#print axioms isLeast_56_15_2
#print axioms coveringNumber_66_18_2_eq
#print axioms isLeast_66_18_2
#print axioms coveringNumber_69_19_2_eq
#print axioms isLeast_69_19_2
#print axioms coveringNumber_80_22_2_eq
#print axioms isLeast_80_22_2
#print axioms coveringNumber_67_18_2_eq
#print axioms isLeast_67_18_2
#print axioms coveringNumber_70_15_2_eq
#print axioms isLeast_70_15_2
#print axioms coveringNumber_73_13_2_eq
#print axioms isLeast_73_13_2
#print axioms coveringNumber_62_17_2_eq
#print axioms isLeast_62_17_2
#print axioms coveringNumber_65_14_2_eq
#print axioms isLeast_65_14_2
#print axioms coveringNumber_48_13_2_eq
#print axioms isLeast_48_13_2
#print axioms CoveringC73.Gen.local_lemma4
#print axioms CoveringC73.Gen.cert4_sound
#print axioms CoveringC73.Gen.not_covers_of_caseOK4
