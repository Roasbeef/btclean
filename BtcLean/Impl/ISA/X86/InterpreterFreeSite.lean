import BtcLean.Impl.ISA.X86.InterpreterBody
import BtcLean.Impl.ISA.X86.InterpreterLoaded
import BtcLean.Impl.ISA.X86.InterpreterReached

/-!
  # The release of a vector in the frame on x86-64

  Checked claims:
  * `FreeSite.of`: the code after the pushes releases the block of a vector
    in the frame if there is one.
-/

namespace BtcLean.Impl.ISA.X86.Interpreter

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.CheckSig
open StackBlock (spots)

set_option maxRecDepth 65536

/-- The code calls the release unless the pointer is null. The place where it
starts can depend on the size. -/
def FreeStart (slot : Word) (start : Nat → Nat) (back next : Nat)
    (pre : Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp t : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄ ⦃n : Nat⦄,
    Linked p m → StackRoom p 65760 1856 0 sp → r 4 = sp → r 5 = sp + 1840#64 →
    pre t n r → readLE m (sp + slot) 8 = t → readLE m (sp + slot + 16#64) 8 = t + word n →
    (n = 0 ↔ t = 0) →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 (start n), r, f, m, fs⟩ (fun u => ∃ g,
      g 5 = r 5 ∧ g 12 = r 12 ∧
      if n = 0 then Reached fs sp g next m u
      else Calling sp fs g m (HeapService.delete).base (evalEntry + BitVec.ofNat 64 back) u ∧
        u.regs 7 = t ∧ u.regs 6 = word n)

/-- The code after the release. -/
def FreeBack (back next : Nat) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃m : Memory⦄ ⦃fs sp : Word⦄ ⦃r : Nat → Word⦄ ⦃f : Flags⦄,
    Linked p m → r 4 = sp →
    CheckedArrives p ⟨evalEntry + BitVec.ofNat 64 back, r, f, m, fs⟩ (Reached fs sp r next m)

/-- The code from `start` to `next` releases the vector in the slot. -/
def FreeSite (slot : Word) (start : Nat → Nat) (next : Nat)
    (pre : Word → Nat → (Nat → Word) → Prop) : Prop :=
  ∀ ⦃p : Permissions⦄ ⦃H : Heap (Data p)⦄ ⦃lib : Library⦄ ⦃S : Word × Nat⦄ ⦃base init : Memory⦄
    ⦃fs : Word⦄ ⦃E : EvalCall⦄ ⦃mine : List (Word × Nat)⦄ ⦃k n : Nat⦄ ⦃old : Word⦄ ⦃room : Nat⦄
    ⦃last : List UInt8⦄ ⦃out : Word⦄ ⦃cap : Nat⦄ ⦃rows : List StackRow⦄ ⦃vs : List Spare⦄
    ⦃t : Word⦄ ⦃bytes : List UInt8⦄ ⦃u : State⦄ ⦃post : State → Prop⦄,
    EvalFixed p H lib S base init fs E →
    Loaded H S base init E mine k u.mem n old room last out cap rows (⟨slot, t, bytes⟩ :: vs) [] →
    bytes.length ≤ 520 → EvalSite fs E (evalEntry + BitVec.ofNat 64 (start bytes.length)) u →
    pre t bytes.length u.regs →
    (∀ v, Loaded H S base init E mine k v.mem n old room last out cap rows vs [] →
      EvalSite fs E (evalEntry + BitVec.ofNat 64 next) v → Served p lib post v) →
    Served p lib post u

variable {slot : Word} {start : Nat → Nat} {backN next : Nat}
  {pre : Word → Nat → (Nat → Word) → Prop}

/-- The parts together release the vector. -/
theorem FreeSite.of (startC : FreeStart slot start backN next pre) (backC : FreeBack backN next)
    (user : (evalEntry + BitVec.ofNat 64 backN).toNat < 2 ^ 47) :
    FreeSite slot start next pre := by
  intro p H lib S base init fs E mine k n old room last out cap rows vs t bytes u post fixed h
    short site at_ goal
  have linked := fixed.linked.work fixed.ses h.stage.work
  have vec := h.vecs _ List.mem_cons_self
  have now : Loaded H S base init E mine k u.mem n old room last out cap rows vs
      (scriptBlocks t bytes.length) :=
    ⟨by simpa [Spare.blocks] using h.stage, fun v mem => h.vecs v (List.mem_cons_of_mem _ mem),
      fun v mem => h.slots v (List.mem_cons_of_mem _ mem), (List.nodup_cons.mp h.nodup).2⟩
  obtain ⟨pc, r, f, m, fsU⟩ := u
  obtain ⟨pcE, top, frameU, scriptU, tls, df⟩ := site
  dsimp only at *
  subst pcE tls
  obtain ⟨-, v, path, g, g5, g12, req⟩ := startC (f := f) (fs := fsU) linked
    (fixed.frame.room fixed.ses (by decide)) top frameU at_ vec.first vec.stop vec.null
  refine .code path ?_
  have dfV := path.direction.trans df
  by_cases none : bytes.length = 0
  · rw [ite_eq_left none] at req
    rw [none, scriptBlocks_none] at now
    exact goal v (req.mem.symm ▸ now) ⟨req.pc, req.top, (req.kept 5 (by decide)).trans
      (g5.trans frameU), (req.kept 12 (by decide)).trans (g12.trans scriptU), req.tls, dfV⟩
  rw [ite_eq_right none] at req
  obtain ⟨call, block, count⟩ := req
  rw [blocks_some none] at now
  refine (now.calls fixed ((link_changes call).parts (List.forall_mem_singleton.mpr
    ⟨_, List.mem_cons_self, .offsets (by decide)⟩))).destroy fixed call dfV user block count
    (by omega) fun z siteZ _ last => ?_
  have linkedZ := fixed.linked.work fixed.ses last.stage.work
  obtain ⟨pcZ, rZ, fZ, mZ, fsZ⟩ := z
  obtain ⟨pcE, topZ, keptZ, tlsZ, dfZ⟩ := siteZ
  dsimp only at *
  subst pcE tlsZ
  obtain ⟨-, x, pathX, siteX⟩ := backC (f := fZ) (fs := fsZ) linkedZ topZ
  exact .code pathX (goal x (siteX.mem.symm ▸ last) ⟨siteX.pc, siteX.top,
    (siteX.kept 5 (by decide)).trans ((keptZ 5 (by decide)).trans (g5.trans frameU)),
    (siteX.kept 12 (by decide)).trans ((keptZ 12 (by decide)).trans (g12.trans scriptU)),
    siteX.tls, pathX.direction.trans dfZ⟩)

end BtcLean.Impl.ISA.X86.Interpreter
