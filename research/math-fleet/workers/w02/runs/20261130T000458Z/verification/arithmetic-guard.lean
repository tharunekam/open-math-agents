example {n r h s t e : ℝ}
    (hn : 0 < n) (hr : 0 ≤ r) (he : 0 ≤ e)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hsn : s ≤ n) (htn : t ≤ n)
    (row : s * (r + h - (n - t)) ≤ e)
    (col : t * (r + h - (n - s)) ≤ e)
    (large : h < s → h < t → r * s * t ≤ n * e) :
    r * (s + t - n) ≤ e :=
  _root_.HourlyFactorResearch.cut_arithmetic hn hr he hs ht hsn htn row col large

#print axioms HourlyFactorResearch.cut_arithmetic
