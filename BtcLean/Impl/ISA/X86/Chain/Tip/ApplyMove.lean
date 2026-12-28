import BtcLean.Impl.ISA.RV64.Parse.CopyWord
import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyGrow

/-!
  # Core's `ConnectTip` on x86-64 copies the records into the larger block

  Checked claims:
  * `leads_moveCopy`: the loop that copies the records.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.RV64.Parse (copy_word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e w a s mode code : Word}
  {c k z n o : Nat} {m0 m mid base : Memory} {r u : Nat → Word} {g : Flags} {i : Stage}
  {V W : ChainView} {R ts us own : List (Word × Nat)} {f : TipPhase} {xs : List TipBlock}
  {vs : List Word} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The program copies one record. -/
private theorem move_record
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (new : NewList (user p) H T a s o vs base) (few : 48 * o ≤ largeLimit) {l : Nat} (less : l < o)
    (regs : MoveRegs r w a s o u) (u0 : u 0 = a + BitVec.ofNat 64 (24 * l))
    (u2 : u 2 = s + BitVec.ofNat 64 (24 * l)) (step : Changes [(s, 24 * l)] base mid)
    (copy : Copy base mid s a (24 * l))
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      ((s, 48 * o) :: own) n mid)
    (next : ∀ q g heap, MoveRegs r w a s o q → q 0 = a + BitVec.ofNat 64 (24 * (l + 1)) →
      q 2 = s + BitVec.ofNat 64 (24 * (l + 1)) → Changes [(s, 24 * (l + 1))] base heap →
        Copy base heap s a (24 * (l + 1)) → ApplyState p lib H (B xs) K T fs r m V R ts i mode
          code us f W ((s, 48 * o) :: own) n heap →
            Leads p lib ⟨if a + BitVec.ofNat 64 (24 * o) = a + BitVec.ofNat 64 (24 * (l + 1)) then
              coreAMD64ConnectTipBase + 3829#64 else coreAMD64ConnectTipBase + 3800#64, q, g,
                heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 3800#64, u, g, mid, fs⟩ post := by
  have wide := few
  unfold largeLimit at few
  have ⟨u4, u5, u13, u15, u14, u12, u6, u3, df⟩ := regs
  have ⟨_, later⟩ := state.base entry.ready.later
  have code' := (entry.act.frozen later) .connectTip
  have from_ : Owned (reads p) (writes p) 8 (a + BitVec.ofNat 64 (24 * l), 24) :=
    owned_record new.old.own (by omega)
  have to_ : Owned (reads p) (writes p) 8 (s + BitVec.ofNat 64 (24 * l), 24) := by
    refine owned_record (cap := 2 * o) ?_ (by omega)
    rw [show 8 * (3 * (2 * o)) = 48 * o by omega]
    exact ⟨⟨by have := new.own.aligned; dsimp only at this ⊢; omega, new.own.read⟩,
      new.own.write⟩
  have gap : Apart (s + BitVec.ofNat 64 (24 * l), 24) (a + BitVec.ofNat 64 (24 * l), 24) :=
    (new.off.mono (part_slice (by omega))).mono_right (part_slice (by omega))
  have part : Part (s + BitVec.ofNat 64 (24 * l), 24) (s, 48 * o) := part_slice (by omega)
  have after (b : Word) : b + BitVec.ofNat 64 (24 * (l + 1)) =
      b + BitVec.ofNat 64 (24 * l) + 24#64 := by
    rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have old (j : Nat) (fit : j ≤ 16) :
      readLE mid (a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 j) 8 =
        readLE base (a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 j) 8 := by
    refine read_copied (changes_copy step (List.forall_mem_singleton.mpr ?_))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (new.off.mono (.head (by omega))).mono_right (part_slice (by omega))
  have zero := old 0 (by decide)
  rw [show a + BitVec.ofNat 64 (24 * l) + BitVec.ofNat 64 0 = a + BitVec.ofNat 64 (24 * l) from
    BitVec.add_zero _] at zero
  have one := old 8 (by decide)
  have two := old 16 (by decide)
  have front : ∀ {fin}, Changes [(s + BitVec.ofNat 64 (24 * l), 24)] mid fin →
      Copy base fin s a (24 * l) := fun stored => by
    refine copy_keep copy stored (List.forall_mem_singleton.mpr ?_)
    have := slice_apart (a := s) (o := 0) (k := 24 * l) (q := 24 * l) (j := 24) (by omega)
      (by omega)
    rwa [show s + BitVec.ofNat 64 0 = s from BitVec.add_zero s] at this
  have last : Part (s + BitVec.ofNat 64 (24 * l), 24) (s, 24 * (l + 1)) := part_slice (by omega)
  obtain ⟨F, at_F⟩ : ∃ F, a + BitVec.ofNat 64 (24 * l) = F := ⟨_, rfl⟩
  obtain ⟨G, at_G⟩ : ∃ G, s + BitVec.ofNat 64 (24 * l) = G := ⟨_, rfl⟩
  rw [after a, after s] at next
  rw [at_F] at from_ zero one two gap u0 next
  rw [at_G] at to_ gap part u2 next front last
  x_run code'
  refine leads_pause (known := fun fin => Changes [(G, 24)] mid fin ∧
    readLE fin G 8 = readLE base F 8 ∧ readLE fin (G + 8#64) 8 = readLE base (F + 8#64) 8 ∧
      readLE fin (G + 16#64) 8 = readLE base (F + 16#64) 8)
    ⟨by region, three_words _ _ _ _ _⟩ ?_
  rintro fin ⟨stored, first, second, third⟩
  have whole : Copy base fin s a (24 * (l + 1)) := by
    rw [show 24 * (l + 1) = 24 * l + 8 + 8 + 8 by omega]
    refine copy_word (copy_word (copy_word (front stored) ?_) ?_) ?_
    · rw [at_F, at_G]
      exact first
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, at_F, at_G]
      exact second
    · rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, at_F, at_G]
      exact third
  have done : Changes [(s, 24 * (l + 1))] base fin :=
    (step.parts (List.forall_mem_singleton.mpr ⟨_, .head _, .head (by omega)⟩)).trans
      (stored.parts (List.forall_mem_singleton.mpr ⟨_, .head _, last⟩))
  have state := state.stored stored (List.forall_mem_singleton.mpr
    ⟨to_.write, (s, 48 * o), by simp, part⟩)
  exact next _ _ fin ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by unfold Forward; x_fact⟩ (by x_fact) (by x_fact) done whole state

/-- The loop that copies the records. The program has copied `l` of `o` records. -/
theorem leads_moveCopy
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (new : NewList (user p) H T a s o vs base) (few : 48 * o ≤ largeLimit) {j l : Nat}
    (all : l + (j + 1) = o) (regs : MoveRegs r w a s o u)
    (u0 : u 0 = a + BitVec.ofNat 64 (24 * l)) (u2 : u 2 = s + BitVec.ofNat 64 (24 * l))
    (step : Changes [(s, 24 * l)] base mid) (copy : Copy base mid s a (24 * l))
    (state : ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
      ((s, 48 * o) :: own) n mid)
    (next : ∀ q g heap, MoveRegs r w a s o q → Changes [(s, 24 * o)] base heap →
      Copy base heap s a (24 * o) → ApplyState p lib H (B xs) K T fs r m V R ts i mode code us f W
        ((s, 48 * o) :: own) n heap →
          Leads p lib ⟨coreAMD64ConnectTipBase + 3829#64, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 3800#64, u, g, mid, fs⟩ post := by
  induction j generalizing l u g mid with
  | zero =>
    refine move_record entry new few (by omega) regs u0 u2 step copy state
      fun q g heap regs _ _ step copy state => ?_
    obtain rfl : o = l + 1 := by omega
    rw [ite_eq_left rfl]
    exact next q g heap regs step copy state
  | succ j loop =>
    refine move_record entry new few (by omega) regs u0 u2 step copy state
      fun q g heap regs u0 u2 step copy state => ?_
    unfold largeLimit at few
    rw [ite_eq_right (place_ne (b := a) (i := 24 * (l + 1)) (j := 24 * o) (by omega)
      (by omega)).symm]
    exact loop (by omega) regs u0 u2 step copy state

end BtcLean.Impl.ISA.X86.Chain
