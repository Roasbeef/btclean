import BtcLean.Impl.ISA.RV64.OpCheckSigDepths
import BtcLean.Impl.ISA.RV64.OpCheckSigImages
import BtcLean.Impl.ISA.RV64.OpCheckSigShared
import BtcLean.Impl.ISA.RV64.ScriptHashSteps

/-!
  # The premises of OP_CHECKSIG inside the opcode loop on RV64

  Checked claims:
  * The premises of the loop beside the Go heap give the memory around a call
    of opcodeCheckSig.
  * The linked data of the opcode stays in place as long as the inputs of the
    loop do.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.RV64.Digest (Service)

variable {p : Permissions} {H : GoHeap} {S V E : Service} {I J : Word → Prop} {m heap : Memory}
  {old g vm pair main x : Word} {depth : Nat}

/-- The stack area of opcodeCheckSig inside the loop. Its frame has 1056 bytes
and lies directly below the dispatcher's. -/
def checkArea (old : Word) (depth : Nat) : StackArea :=
  StackArea.callee ⟨base old, depth, 392⟩ 1232 (depth - 1232) 1104

/-- The frame of the opcode ends at the dispatcher's. -/
theorem checkArea_place (old : Word) (depth : Nat) :
    (checkArea old depth).sp + word 1056 = dispatchBase old :=
  handler_base 1232 1056 _ _ rfl

/-- The premises of the loop describe the memory around the opcode. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.shared
    (w : World p H I m old g vm pair main depth) (deep : 1232 ≤ depth) (list : Span I pair 48) :
    OpCheckSig.Shared H (checkArea old depth) I old vm pair main m := by
  have low := w.frame.held.deep
  dsimp only at low
  have f : GoFrame p H (checkArea old depth) g I m m :=
    w.frame.callee (by dsimp only; omega) (by dsimp only; omega) (by decide)
  have outer := w.frame.callee (k := 176) (d := 0) (top := 568) (by dsimp only; omega)
    (show 568 ≤ 176 + 392 by decide) (by decide)
  have own := w.engine.callee w.frame (k := 1232) (d := depth - 1232) (top := 1104)
    (by dsimp only; omega) (by dsimp only; omega)
  have items := w.items.callee w.frame (k := 1232) (d := depth - 1232) (top := 1104)
    (by dsimp only; omega) (by dsimp only; omega)
  have area := outer.used.area
  rw [show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).sp = dispatchBase old from
    dispatch_below.symm, show (StackArea.callee ⟨base old, depth, 392⟩ 176 0 568).top = 568 from
    rfl] at area
  have place : (checkArea old depth).sp.toNat + 1056 = (dispatchBase old).toNat := by
    rw [dispatch_below, StackArea.below_nat (by omega)]
    have : (checkArea old depth).sp.toNat = (base old).toNat - 1232 :=
      StackArea.below_nat (by dsimp only; omega)
    omega
  have step : (dispatchBase old).toNat = (base old).toNat - 176 := by
    rw [dispatch_below, StackArea.below_nat (by omega)]
  have range : ∀ {b : Word} {n : Nat}, Span I b n → Span ((checkArea old depth).Spared H m) b n :=
    fun span => span.mono fun x mem => ⟨f.off x mem, f.safe x mem⟩
  exact {
    place := checkArea_place old depth
    used := f.used
    frames := front (area.mono fun _ h => h.live) (by decide)
    upper := by
      have part := area.field 104 368 (by decide)
      refine ⟨part.1, fun i hi => ⟨?_, (part.2 i hi).deeper (by omega)⟩⟩
      have whole := area.1
      have lowest : ((checkArea old depth).sp - word (checkArea old depth).depth).toNat =
          (checkArea old depth).sp.toNat - (depth - 1232) :=
        StackArea.below_nat (by change depth - 1232 ≤ _; omega)
      have at_ : (dispatchBase old + 104 + BitVec.ofNat 64 i).toNat =
          (dispatchBase old).toNat + 104 + i := by
        rw [BitVec.add_assoc, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
        change ((dispatchBase old).toNat + (104 + i % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 = _
        omega
      change depth - 1232 + 1104 ≤ (dispatchBase old + 104 + BitVec.ofNat 64 i -
        ((checkArea old depth).sp - word (checkArea old depth).depth)).toNat
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), at_, lowest]
      omega
    live := fun _ _ span _ => range span
    engine := ⟨own.off.1, fun i hi => ⟨own.off.2 i hi, own.safe.2 i hi⟩⟩
    pair := range list
    items := ⟨items.off.1, fun i hi => ⟨items.off.2 i hi, items.safe.2 i hi⟩⟩ }

/-- The linked data of the opcode at a later memory, with more inputs. -/
theorem _root_.BtcLean.Impl.ISA.RV64.OpCheckSig.Images.later {a b : StackArea}
    (h : OpCheckSig.Images p H I old S V E b g m) (f : GoFrame p H a g I m heap)
    (wide : ∀ x, I x → J x) : OpCheckSig.Images p H J old S V E b g heap := by
  have far {x : Word} (h : OpCheckSig.Far p I old x) : OpCheckSig.Far p J old x :=
    ⟨h.read, wide x h.live, h.away⟩
  have all {c : Word} {n : Nat} (h : Span (OpCheckSig.Far p I old) c n) :
      Span (OpCheckSig.Far p J old) c n := h.mono fun _ => far
  have read {c : Word} {n : Nat} (h : Span (OpCheckSig.Far p I old) c n) :
      readLE heap c n = readLE m c n := f.read (h.mono fun _ h => h.live)
  exact {
    services := fun s mem x im =>
      ⟨far (h.services s mem x im).1, (f.same x (h.services s mem x im).1.live).trans
        (h.services s mem x im).2⟩
    data := fun t mem => ⟨all (h.data t mem).1, fun i hi =>
      (f.same _ ((h.data t mem).1.2 i hi).live).trans ((h.data t mem).2 i hi)⟩
    code := fun t mem => by
      obtain ⟨image, ex, span, gap⟩ := h.code t mem
      exact ⟨f.mapped span image, ex, span.mono wide, gap⟩
    slot := all h.slot
    records := all h.records
    hits := all h.hits
    scalar := ⟨far h.scalar.1, (f.same _ h.scalar.1.live).trans h.scalar.2⟩
    barrier := ⟨all h.barrier.1, (read h.barrier.1).trans h.barrier.2⟩
    guard := ⟨all h.guard.1, h.guard.2⟩
    bound := by rw [read h.guard.1]; exact h.bound
    mark := by rw [read h.guard.1]; exact h.mark }

end BtcLean.Impl.ISA.RV64.ScriptHash
