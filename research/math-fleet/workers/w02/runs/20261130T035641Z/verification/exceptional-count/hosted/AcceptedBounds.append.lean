
namespace FleetResearchReplay

theorem h3_bounds (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Erdos1013.h3 k ∧ Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1) :=
  Erdos1013Ratio.bounds k hk

end FleetResearchReplay
