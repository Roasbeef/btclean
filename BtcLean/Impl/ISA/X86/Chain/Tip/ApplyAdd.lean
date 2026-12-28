import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyPush
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyRenew

/-!
  # The connected block in the list of Core's `ConnectTip` on x86-64

  Checked claims:
  * `leads_addBlock`: the program adds the block in hand and a new empty record to the list. It
    requests a larger block when the list is full.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e a b t w E mode code : Word}
  {c k z n cap : Nat} {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock}
  {post : State → Prop}

/-- The program adds the block in hand and a new empty record to the list. -/
theorem leads_addBlock
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      (traceParts T.trace a cap ++ applyParts r) n mid)
    (kept : ApplyStored K T r e b t w u mid) (u4 : u 4 = r 4 - 1480#64)
    (trace : TraceAt (user p) H T.trace a cap xs mid) (real : b ≠ 0#64)
    (place : E = a + BitVec.ofNat 64 (24 * xs.length)) (held : f.held = some ⟨e, b, t, 1⟩)
    (wide : 48 * (xs.length + 1) ≤ largeLimit)
    (enough : n + units (48 * (xs.length + 1)) ≤ applyRoom c z)
    (next : ∀ q g heap n', q 4 = r 4 - 1480#64 → q 5 = r 4 - 8#64 → q 13 = w → Forward q →
      n' ≤ n + units (48 * (xs.length + 1)) →
        ApplyState p lib H C K T fs r m V R ts { i with news := i.news + 1 } mode code us
          { f with held := none } W (applyParts r) n' heap →
            Leads p lib ⟨coreAMD64ConnectTipBase + 1325#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 2837#64, u, g, mid, fs⟩ post := by
  refine leads_pushFill entry state kept u4 trace real place
    fun q g heap q4 q5 q13 q0 q2 df traced edge filled state => ?_
  have fit : 3 * (xs ++ [(⟨e, b, t, 1⟩ : TipBlock)]).length ≤ 3 * cap := by
    rw [← recordWords_length]
    exact filled.fit
  have size : (xs ++ [(⟨e, b, t, 1⟩ : TipBlock)]).length = xs.length + 1 := by simp
  rw [size] at fit
  have end_ : E + 24#64 = a + BitVec.ofNat 64 (24 * (xs.length + 1)) := by
    rw [place, BitVec.add_assoc, Nat.mul_add, BitVec.ofNat_add]
  have large := wide
  unfold largeLimit at large
  by_cases space : xs.length + 2 ≤ cap
  · have small : 24 * cap < 2 ^ 64 := by
      have := trace.small
      unfold largeLimit at this
      omega
    have more : E + 24#64 ≠ a + BitVec.ofNat 64 (24 * cap) := fun same => by
      rw [end_, BitVec.add_comm a, BitVec.add_comm a] at same
      have fitted : 24 * (xs.length + 1) < 2 ^ 64 := by omega
      have := congrArg (fun z => (z - a).toNat) same
      simp only [BitVec.add_sub_cancel, BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt fitted, Nat.mod_eq_of_lt small] at this
      omega
    rw [ite_eq_right more]
    exact leads_pushRoom entry state q4 q5 df filled space place q0 q2 held
      fun q g heap q4 q5 q13' df state =>
        next q g heap n q4 q5 (q13'.trans q13) df (by omega) state
  obtain rfl : cap = xs.length + 1 := by omega
  rw [ite_eq_left end_]
  refine leads_growNew entry state q4 q5 q13 df (q0.trans end_) traced edge filled (by omega) wide
    enough fun q g heap s regs q0 q2 traced new state => ?_
  have start : BitVec.ofNat 64 (24 * 0) = 0#64 := rfl
  refine leads_moveCopy (j := xs.length) (l := 0) entry new wide (by omega) regs
    (by rw [q0, start, BitVec.add_zero]) (by rw [q2, start, BitVec.add_zero]) Changes.refl
    (fun _ lt => absurd lt (by omega)) state fun q g mid regs step copy state => ?_
  have apart : Apart (s, 48 * (xs.length + 1)) (applyLow r) := by
    have ⟨_, _, _, run⟩ := state.1
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp run.off).2).1 (applyLow r) (by simp)
  have traced : readLE mid (r 4 - 1456#64) 8 = T.trace := by
    refine (read_copied (changes_copy step (List.forall_mem_singleton.mpr ?_))).trans traced
    exact (apart.mono (show Part (s, 24 * (xs.length + 1)) (s, 48 * (xs.length + 1)) by
      region)).mono_right (show Part (r 4 - 1456#64, 8) (applyLow r) by region)
  refine leads_moveEnd (xs := xs) (h := ⟨e, b, t, 1⟩) (o := xs.length + 1) (w := w) (a := a)
    (s := s) (base := _) entry new wide rfl regs step copy traced state held rfl
    fun q g heap q4 q5 q13 df state => ?_
  exact next q g heap (n + units (48 * (xs.length + 1))) q4 q5 q13 df (Nat.le_refl _) state

end BtcLean.Impl.ISA.X86.Chain
