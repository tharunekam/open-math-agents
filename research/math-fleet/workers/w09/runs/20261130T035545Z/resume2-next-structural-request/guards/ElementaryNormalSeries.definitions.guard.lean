/-!
Explicit expected types for all 11 constructive definitions in the frozen
ElementaryNormalSeries source. Data-valued guards are named definitions.
Canonical structures inside the source definitions are used unchanged.
No compilation or actual axiom result is asserted by this guard fragment.
-/

namespace OMA.Research.ElementaryNormalSeries.DefinitionGuards

universe u v

def comapProjection {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (K : Subgroup B) : K.comap π →* K :=
  _root_.ElementaryNormalSeries.comapProjection π K

def comapProjectionKernelEquiv {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (K : Subgroup B) :
    (_root_.ElementaryNormalSeries.comapProjection π K).ker ≃ π.ker :=
  _root_.ElementaryNormalSeries.comapProjectionKernelEquiv π K

def commGroupOfCommuting {G : Type u} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) : CommGroup G :=
  _root_.ElementaryNormalSeries.commGroupOfCommuting hcomm

def primeTorsionModule {V : Type u} [AddCommGroup V]
    (p : ℕ) [Fact p.Prime] (hV : ∀ x : V, p • x = 0) :
    Module (ZMod p) V :=
  _root_.ElementaryNormalSeries.primeTorsionModule p hV

noncomputable def primeDimension {G : Type u} [Group G]
    (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : G, a * b = b * a) (hpow : ∀ a : G, a ^ p = 1) : ℕ :=
  _root_.ElementaryNormalSeries.primeDimension p hcomm hpow

def pullbackLayer {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) {L K : Subgroup B}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) :
    _root_.ElementaryNormalSeries.ElementaryLayer (L.comap π) (K.comap π) :=
  _root_.ElementaryNormalSeries.pullbackLayer π hπ layer

def chain_concat {G : Type u} [Group G]
    {L M K : Subgroup G} {a b r s : ℕ}
    (lower : _root_.ElementaryNormalSeries.Chain L M a r)
    (upper : _root_.ElementaryNormalSeries.Chain M K b s) :
    _root_.ElementaryNormalSeries.Chain L K (b + a) (s * r) :=
  _root_.ElementaryNormalSeries.Chain.concat lower upper

def chain_pullback {G : Type u} [Group G] {B : Type v} [Group B]
    (π : G →* B) (hπ : Function.Surjective π) {L K : Subgroup B} {d q : ℕ}
    (chain : _root_.ElementaryNormalSeries.Chain L K d q) :
    _root_.ElementaryNormalSeries.Chain (L.comap π) (K.comap π) d q :=
  _root_.ElementaryNormalSeries.Chain.pullback π hπ chain

def lowerInsideEquiv {G : Type u} [Group G] {L K : Subgroup G}
    (hLK : L ≤ K) : (L.comap K.subtype) ≃ L :=
  _root_.ElementaryNormalSeries.lowerInsideEquiv hLK

noncomputable def factorDimension {G : Type u} [Group G] {L K : Subgroup G}
    (layer : _root_.ElementaryNormalSeries.ElementaryLayer L K) : ℕ :=
  _root_.ElementaryNormalSeries.ElementaryLayer.factorDimension layer

noncomputable def layerOfElementaryNormal {G : Type u} [Group G] [Finite G]
    (N : Subgroup G) (hN : N.Normal) (hN_ne : N ≠ ⊥) (p : ℕ) [Fact p.Prime]
    (hcomm : ∀ a b : N, a * b = b * a) (hpow : ∀ a : N, a ^ p = 1) :
    _root_.ElementaryNormalSeries.ElementaryLayer (⊥ : Subgroup G) N :=
  _root_.ElementaryNormalSeries.layerOfElementaryNormal N hN hN_ne p hcomm hpow

end OMA.Research.ElementaryNormalSeries.DefinitionGuards
