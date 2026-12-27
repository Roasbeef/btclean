import BtcLean.Impl.ISA.RV64.ScriptHashEntered
import BtcLean.Impl.ISA.RV64.ScriptHashEnd
import BtcLean.Impl.ISA.RV64.ScriptHashFinal
import BtcLean.Impl.ISA.RV64.ScriptHashPayload
import BtcLean.Impl.ISA.RV64.ScriptHashSignature

/-!
  # The end of Execute on RV64 for a one-key redeem script

  Checked claims:
  * From the first opcode of `<key> OP_CHECKSIG`, every run returns to the
    caller of Execute. The error is nil if and only if the rule accepts the
    signature.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Script (SpendContext)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.Digest (Service)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {post : State → Prop}
  {I : Word → Prop} {m heap : Memory} {old g vm pair arr main ra data cap q txs sigPtr : Word}
  {bytes sig : List UInt8} {key : Script.Token} {flags : Script.Flags} {ctx : SpendContext}
  {t : State} {depth d e fee budget sigCap : Nat}

/-- An object that the routine only reads becomes a fixed input. -/
theorem _root_.BtcLean.Impl.ISA.RV64.Execute.World.hold {o : Word} {n : Nat}
    (w : World p H I m old g vm pair main depth)
    (own : GoKept p H ⟨base old, depth, 392⟩ I o n m)
    (miss : DisjointRead o n vm 440 ∧ DisjointRead o n main (24 * 1003))
    (script : ParseInput p I m old g data cap bytes) :
    World p H (fun x => I x ∨ Inner o n x) m old g vm pair main depth :=
  w.protect (fun x mem => by rw [← inner_at (o := o) x]; exact own.off.2 _ mem)
    (fun x mem => by rw [← inner_at (o := o) x]; exact own.safe.2 _ mem)
    (fun _ mem => inner_apart miss.1.flip mem) (fun _ mem => inner_apart miss.2.flip mem) script

/-- The item of a verdict. -/
def verdictItem (bit : Bool) : List UInt8 := if bit then [1] else []

/-- From the end of the redeem script to the caller of Execute. -/
theorem closeRun {ptr : Word} {bit : Bool} {ordinal count : Nat}
    (boxes : Boxes p lib H)
    (w : World p H I t.mem old g vm pair main depth) (tools : Tools p I t.mem)
    (script : ParseInput p I t.mem old g data cap bytes) (small : bytes.length ≤ 10000)
    (bound : d + 1 ≤ 1000) (apart : DisjointRead main (24 * 1003) vm 440)
    (after : PushAfter (Wide H I old) t.mem old vm main ra g data 2 bytes
      bytes.length cap.toNat (d + 1) ordinal count t)
    (size : readLE t.mem (vm + word 136) 8 = 3) (even : ra &&& ~~~1 = ra)
    (closing : Closing t.mem vm d)
    (clean : readLE t.mem (vm + word 0) 4 &&& 32 = 0)
    (own : bit = true → GoKept p H ⟨base old, depth, 392⟩ I ptr 1 t.mem ∧ t.mem ptr = 1 ∧
      DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003))
    (top : NewEngine.SliceAt t.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat))
    (room : H.charge 24 + H.charge 24 ≤ H.room t.mem)
    (next : ∀ u, u.pc = ra → u.regs 2 = old + 200 → u.regs 27 = g →
      (u.regs 10 == 0) = bit → (∀ x, I x → u.mem x = t.mem x) → Served p lib post u) :
    Served p lib post t := by
  -- The verdict becomes an input.
  obtain ⟨J, wide, w1, view⟩ : ∃ J : Word → Prop, (∀ x, I x → J x) ∧
      World p H J t.mem old g vm pair main depth ∧ (bit = true → J ptr ∧ p.readable ptr ∧
        t.mem ptr = 1) := by
    cases bit with
    | false => exact ⟨I, fun _ => id, w, nofun⟩
    | true =>
      obtain ⟨own, one, miss⟩ := own rfl
      refine ⟨_, fun _ => .inl, w.hold own miss script, fun _ => ⟨.inr ?_, ?_, one⟩⟩
      · rw [Inner, BitVec.sub_self]
        decide
      · simpa using own.read.2 0 (by decide)
  have script1 := script.rebase (J := J) (heap := t.mem) (fun _ _ => rfl) wide
  refine endRun boxes w1 (tools.after w.frame wide) script1 small bound apart after.rebase
    (by omega) fun u ended => ?_
  obtain ⟨at_, stack, thread, world, frame, grown, engine, items, slots⟩ := ended
  have script2 := script1.rebase (J := J) frame.same fun _ => id
  have left := grown.room
  obtain ⟨f152, f136, f424, f360, f312, f328⟩ := after.fields
  obtain ⟨c0, c256, c264, c280, c288⟩ := after.calls
  have field (off k : Nat) (fits : off + k ≤ 440) (gap : off + k ≤ 160 ∨ 168 ≤ off) :=
    engine off k fits gap
  have row (o : Nat) (fits : o + 8 ≤ 24) :
      readLE u.mem (StackPush.slot main d + word o) 8 =
        readLE t.mem (StackPush.slot main d + word o) 8 := by
    have h := items (24 * d + o) 8 (by omega)
    rwa [show main + word (24 * d + o) = StackPush.slot main d + word o by
      rw [StackPush.slot, word, word, word, BitVec.ofNat_add, BitVec.add_assoc]] at h
  have length_ : (verdictItem bit).length = bit.toNat := by cases bit <;> rfl
  have spanOf (P : Word → Prop) (yes : bit = true → P ptr) :
      Span P ptr (verdictItem bit).length := by
    cases bit with
    | false => exact ⟨by have := ptr.isLt; change _ + 0 ≤ _; omega, fun i hi =>
        absurd hi (Nat.not_lt_zero i)⟩
    | true => exact ⟨ptr.isLt, fun i hi => by
        obtain rfl : i = 0 := by
          change i < 1 at hi
          omega
        simpa using yes rfl⟩
  have input := spanOf J fun yes => (view yes).1
  have env := world.env
  have last : Last p u.mem old vm main ra ptr (word bit.toNat) d (verdictItem bit) := {
    calls := ⟨(slots 0 (by decide)).trans c0, (slots 256 (by decide)).trans c256,
      (slots 264 (by decide)).trans c264, (slots 280 (by decide)).trans c280,
      (slots 288 (by decide)).trans c288⟩
    even := even
    index := (field 152 8 (by decide) (by decide)).trans f152
    size := (field 136 8 (by decide) (by decide)).trans size
    closing := closing.kept (field 82 1 (by decide) (by decide))
      (field 384 8 (by decide) (by decide))
      (field 392 8 (by decide) (by decide))
    tap := (field 424 8 (by decide) (by decide)).trans f424
    clean := by
      rw [show readLE u.mem (vm + 0) 4 = _ from field 0 4 (by decide) (by decide)]
      exact clean
    header := by
      have h0 := field 288 8 (by decide) (by decide)
      have h1 := field 296 8 (by decide) (by decide)
      have h2 := field 304 8 (by decide) (by decide)
      have h := after.header
      simp only [NewEngine.SliceAt, BitVec.add_assoc, BitVec.reduceAdd] at h ⊢
      exact ⟨h0.trans h.1, h1.trans h.2.1, h2.trans h.2.2⟩
    bound := bound
    top := by
      rw [length_]
      exact ⟨(row 0 (by decide)).trans top.1, (row 8 (by decide)).trans top.2.1,
        (row 16 (by decide)).trans top.2.2⟩
    read := spanOf _ fun yes => (view yes).2.1
    frame := by
      have h := world.frame.text input (k := 296) (by dsimp only; decide)
      exact h
    engine := fun i hi => world.engine.apart _ (input.2 i hi)
    small := by rw [length_]; cases bit <;> decide
    view := fun j hj => by
      cases bit with
      | false => exact absurd hj (Nat.not_lt_zero j)
      | true =>
        obtain rfl : j = 0 := by
          change j < 1 at hj
          omega
        rw [show ptr + word 0 = ptr from BitVec.add_zero _]
        exact (frame.same ptr (view rfl).1).trans (view rfl).2.2 }
  refine finalRun boxes world (tools.after w.frame wide |>.after frame fun _ => id) script2
    apart.flip last at_ rfl stack thread (by omega) fun v pc sp g' bit' same => ?_
  refine next v pc sp g' (bit'.trans (by cases bit <;> decide)) fun x mem => ?_
  exact (same x (wide x mem)).trans (frame.same x (wide x mem))

end BtcLean.Impl.ISA.RV64.ScriptHash
