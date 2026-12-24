import BtcLean.Impl.ISA.RV64.ExecuteHashLeave
import BtcLean.Impl.ISA.RV64.ExecuteHashStep
import BtcLean.Impl.ISA.RV64.ScriptHashAdvance
import BtcLean.Impl.ISA.RV64.ScriptHashEqual
import BtcLean.Impl.ISA.RV64.ScriptHashEqualSelect
import BtcLean.Impl.ISA.RV64.ScriptHashHandlers
import BtcLean.Impl.ISA.RV64.ScriptHashHash

/-!
  # OP_HASH160 and OP_EQUAL in the opcode loop on RV64

  Checked claims:
  * From Step, every run of OP_HASH160 comes back to the loop with the digest
    of the top item on the stack.
  * From Step, every run of OP_EQUAL comes back to the loop with the Boolean on
    the stack.
  * The premises of the loop hold again after each opcode.
-/

namespace BtcLean.Impl.ISA.RV64.ScriptHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.RV64.SavedStack
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {post : State → Prop} {I : Word → Prop}
  {m : Memory} {old g vm pair main ra data cap index value vcap left right lcap rcap : Word}
  {bytes item : List UInt8} {step : State} {depth pos d e fee ordinal count : Nat}

/-- The frame of the handler, below the dispatcher. -/
theorem handler_base (k j : Nat) (n t : Nat) (eq : 176 + j = k) :
    (StackArea.callee ⟨base old, depth, 392⟩ k n t).sp + word j = dispatchBase old := by
  subst eq
  rw [dispatch_below, StackArea.callee, show word (176 + j) = word 176 + word j from
    BitVec.ofNat_add _ _]
  grind

/-- The area of a handler lies below the frame of the dispatcher. -/
theorem handler_base_le {k j n t : Nat} (eq : 176 + j = k) (fits : k ≤ (base old).toNat) :
    (StackArea.callee ⟨base old, depth, 392⟩ k n t).sp.toNat ≤ (dispatchBase old).toNat := by
  rw [dispatch_below, StackArea.below_nat (by omega)]
  exact le_of_eq_of_le (StackArea.below_nat fits) (by dsimp only; omega)

/-- The bytes that the handler may write, seen from the dispatcher. -/
theorem handler_gap {a x : Word} {j n : Nat} (sp : a + word j = dispatchBase old)
    (room : j ≤ 120 ∧ j + 184 = n) (gap : 304 ≤ (x - (dispatchBase old - word 256)).toNat) :
    n ≤ (x - (a - word 136)).toNat := by
  rw [← sp] at gap
  obtain ⟨y, hy⟩ : ∃ y, y = x - (a + word j - word 256) := ⟨_, rfl⟩
  have eq : x - (a - word 136) = y - word (120 - j) := by
    rw [hy]
    have split : word 256 = word j + word (120 - j) + word 136 := by
      rw [word, word, word, word, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 1
      omega
    rw [split]
    grind
  rw [← hy] at gap
  have small : (word (120 - j)).toNat = 120 - j := by
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [eq, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), small]
  omega

/-- OP_HASH160 replaces the top item by its digest, in a new array. -/
theorem hashStep (make : CreatesHash p lib H) (hash : Hashes160 p lib H e fee)
    (w : World p H I m old g vm pair main depth) (deep : 432 ≤ depth ∧ 288 + e ≤ depth)
    (code : Handlers p I m) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (fun x => I x ∨ H.records x) m old vm main ra g data index bytes pos
      cap.toNat (d + 1) ordinal count step)
    (valid : ScriptIndex index) (bound : d + 1 ≤ 1000) (limit : count < 201)
    (small : bytes.length ≤ 10000) (inside : pos < bytes.length) (byte : bytes[pos] = 169)
    (elem : SliceAt step.mem (StackPush.slot main d) value (word item.length) vcap)
    (input : Span I value item.length ∧ Span p.readable value item.length)
    (contents : ∀ i (hi : i < item.length), m (value + word i) = item[i].toBitVec)
    (fits : item.length ≤ vcap.toNat ∧ vcap.toNat < 2 ^ 63)
    (room : H.charge 20 + fee ≤ H.room m)
    (next : ∀ u ptr, Advanced p H I m step.mem old g vm pair main ra data index bytes depth
        (pos + 1) cap.toNat (d + 1) ordinal (count + 1) (H.charge 20 + fee) d u →
      GoOwned p H ⟨base old, depth, 392⟩ I ptr 20 u.mem →
      DisjointRead ptr 20 vm 440 ∧ DisjointRead ptr 20 main (24 * 1003) →
      (∀ i, i < 20 → u.mem (ptr + word i) = ((Hash160.hash160 item).getD i 0).toBitVec) →
      SliceAt u.mem (StackPush.slot main d) ptr 20 20 → Served p lib post u) :
    Served p lib post step := by
  have env := w.wide script
  have script1 : ParseInput p (fun x => I x ∨ H.records x) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => .inl
  obtain ⟨h, path, at_, call⟩ : CheckedArrives p step (fun h =>
      HandlerFrame p (fun x => I x ∨ H.records x) m old vm main ra g data index bytes pos
        cap.toNat (d + 1) ordinal count step h ∧ HashCall (dispatchBase old) vm g h) := by
    have parsed : Script.Token.read bytes[pos] (bytes.drop (pos + 1)) =
        some (hashToken, bytes.drop (pos + 1)) := by
      rw [byte]
      rfl
    obtain ⟨_, _, layout, stack, _⟩ := PushReady.readHandler (r := fun _ => g) ready valid
      env.held env.setup env.images env.parser script1 env.code env.dispatch env.clear env.free
      env.frame env.array bound small inside parsed
    obtain ⟨h, path, at_⟩ := PushReady.hash (r := fun _ => g) ready valid env.held env.setup
      env.images env.parser script1 env.code env.dispatch env.table env.clear env.free env.frame
      env.array bound limit small inside byte
    obtain ⟨t, read, -, mem⟩ := at_.path
    exact ⟨h, path, read.handlerFrame ready rfl mem env.setup env.parser script1 layout
      env.held.engine env.clear env.free env.frame stack env.array, at_.call⟩
  refine Served.block ⟨h, path, rfl⟩ ?_
  rintro _ rfl
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  have code1 := code.after frame1 fun _ => id
  have low := w1.frame.held.deep
  dsimp only at low
  have f := w1.frame.callee (k := 288) (d := depth - 288) (top := 680) (by dsimp only; omega)
    (show 680 ≤ 288 + 392 by decide) (by decide)
  have own := w1.engine.callee w1.frame (k := 288) (d := depth - 288) (top := 680)
    (by dsimp only; omega) (show 680 ≤ 288 + 392 by decide)
  have items := w1.items.callee w1.frame (k := 288) (d := depth - 288) (top := 680)
    (by dsimp only; omega) (show 680 ≤ 288 + 392 by decide)
  have sp := handler_base (old := old) (depth := depth) 288 112 (depth - 288) 680 rfl
  have same (off : Word) (hoff : off.toNat + 8 ≤ 24) :=
    at_.previous d (by omega) off hoff
  have elem1 : SliceAt h.mem (StackPush.slot main d) value (word item.length) vcap :=
    ⟨(same 0 (by decide)).trans elem.1, (same 8 (by decide)).trans elem.2.1,
      (same 16 (by decide)).trans elem.2.2⟩
  obtain ⟨pc, r, m1⟩ := h
  obtain rfl : pc = _ := call.1
  refine hash160Run make hash f own aligned.1 items aligned.2 apart
    ⟨show 136 ≤ depth - 288 by omega, show e ≤ depth - 288 by omega⟩ (show 160 ≤ 680 by decide)
    code1.hash code1.nip code1.newJump code1.new code1.digest code1.array code1.barrier
    (sp ▸ call) bound at_.header elem1 input
    (fun i hi => (frame1.same _ (input.1.2 i hi)).trans (contents i hi)) fits
    (by have := grown1.room; dsimp only at this ⊢; omega) fun t ptr tpc top tg nil done => ?_
  have place : (StackArea.callee ⟨base old, depth, 392⟩ 288 (depth - 288) 680).sp.toNat ≤
      (dispatchBase old).toNat := handler_base_le (j := 112) rfl (by omega)
  have link := done.link
  rw [show _ + word 112 = dispatchBase old from sp] at link
  refine Served.block (handlerAdvance (reach := 256) (t := t) (h := ⟨_, r, m1⟩)
    (cost := H.charge 20 + fee) w deep.1 script at_ (e := d)
    (by omega) apart (fun {r heap} eq mapped rsp saved access => ?_) (top.trans sp) tg nil
    done.frame.same done.grown link (fun x safe a b c => done.rest x (safe.deeper place)
      (handler_gap (j := 112) (n := 296) sp (by decide) a) b c) done.header) ?_
  · rw [tpc]
    exact leaveHashDispatch mapped env.dispatch.2.1 rsp saved (by decide) access
  rintro u ⟨mem, adv⟩
  refine next u ptr adv ?_ ⟨w1.engine.miss done.fresh, w1.items.miss done.fresh⟩
    (fun i hi => by rw [mem]; exact done.digest i hi) (mem ▸ done.item)
  rw [mem]
  exact .fresh w1.frame done.object.read done.object.write done.fresh fun i hi =>
    (done.object.safe.2 i hi).live

/-- OP_EQUAL replaces the two top items by the result of the comparison. -/
theorem equalStep (makes : GoType.Makes p lib H e)
    (w : World p H I m old g vm pair main depth) (deep : 432 ≤ depth ∧ 296 + e ≤ depth)
    (code : Handlers p I m) (aligned : vm.toNat % 8 = 0 ∧ main.toNat % 8 = 0)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (script : ParseInput p I m old g data cap bytes)
    (ready : PushReady (fun x => I x ∨ H.records x) m old vm main ra g data index bytes pos
      cap.toNat (d + 2) ordinal count step)
    (valid : ScriptIndex index) (bound : d + 2 ≤ 1000) (limit : count < 201)
    (small : bytes.length ≤ 10000) (inside : pos < bytes.length) (byte : bytes[pos] = 135)
    (second : SliceAt step.mem (StackPush.slot main (d + 1)) right 20 rcap)
    (first : SliceAt step.mem (StackPush.slot main d) left 20 lcap)
    (lefts : Span I left 20 ∧ Span p.readable left 20)
    (rights : Span I right 20 ∧ Span p.readable right 20) (distinct : right ≠ left)
    (room : H.charge 1 ≤ H.room m)
    (next : ∀ u ptr bit,
      bit = decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) →
      Advanced p H I m step.mem old g vm pair main ra data index bytes depth
        (pos + 1) cap.toNat (d + 1) ordinal (count + 1) (H.charge 1) d u →
      (bit = true → GoOwned p H ⟨base old, depth, 392⟩ I ptr 1 u.mem ∧ u.mem ptr = 1 ∧
        DisjointRead ptr 1 vm 440 ∧ DisjointRead ptr 1 main (24 * 1003)) →
      SliceAt u.mem (StackPush.slot main d) ptr (word bit.toNat) (word bit.toNat) →
      Served p lib post u) :
    Served p lib post step := by
  have env := w.wide script
  have script1 : ParseInput p (fun x => I x ∨ H.records x) m old g data cap bytes :=
    script.rebase (fun _ _ => rfl) fun _ => .inl
  refine Served.block (PushReady.equal (r := fun _ => g) ready valid env.held env.setup env.images
    env.parser script1 env.code env.dispatch env.table env.clear env.free env.frame env.array bound
    limit small inside byte) ?_
  rintro h ⟨call, at_⟩
  obtain ⟨frame1, grown1, w1⟩ := w.stepped at_.kept script
  have code1 := code.after frame1 fun _ => id
  have low := w1.frame.held.deep
  dsimp only at low
  have f := w1.frame.callee (k := 296) (d := depth - 296) (top := 688) (by dsimp only; omega)
    (show 688 ≤ 296 + 392 by decide) (by decide)
  have own := w1.engine.callee w1.frame (k := 296) (d := depth - 296) (top := 688)
    (by dsimp only; omega) (show 688 ≤ 296 + 392 by decide)
  have items := w1.items.callee w1.frame (k := 296) (d := depth - 296) (top := 688)
    (by dsimp only; omega) (show 688 ≤ 296 + 392 by decide)
  have sp := handler_base (old := old) (depth := depth) 296 120 (depth - 296) 688 rfl
  have second1 : SliceAt h.mem (StackPush.slot main (d + 1)) right 20 rcap :=
    ⟨(at_.previous (d + 1) (by omega) 0 (by decide)).trans second.1,
      (at_.previous (d + 1) (by omega) 8 (by decide)).trans second.2.1,
      (at_.previous (d + 1) (by omega) 16 (by decide)).trans second.2.2⟩
  have first1 : SliceAt h.mem (StackPush.slot main d) left 20 lcap :=
    ⟨(at_.previous d (by omega) 0 (by decide)).trans first.1,
      (at_.previous d (by omega) 8 (by decide)).trans first.2.1,
      (at_.previous d (by omega) 16 (by decide)).trans first.2.2⟩
  have answer : decide (∀ j : Nat, j < 20 → h.mem (right + word j) = h.mem (left + word j)) =
      decide (∀ j : Nat, j < 20 → m (right + word j) = m (left + word j)) :=
    decide_eq_decide.mpr (forall_congr' fun j => forall_congr' fun hj => by
      rw [frame1.same _ (rights.1.2 j hj), frame1.same _ (lefts.1.2 j hj)])
  obtain ⟨pc, r, m1⟩ := h
  obtain rfl : pc = _ := call.1
  obtain ⟨-, link, top, thread, -, -, -, -, receiver⟩ := call
  refine equalRun makes f own aligned.1 items aligned.2 apart
    ⟨show 136 ≤ depth - 296 by omega, show e ≤ depth - 296 by omega⟩ (show 168 ≤ 688 by decide)
    code1.equal code1.nip code1.compareJump code1.compare code1.newJump code1.new code1.byte
    code1.barrier link (by decide) (top.trans sp.symm) thread receiver bound at_.header second1
    first1 lefts rights distinct (by have := grown1.room; dsimp only at this ⊢; omega)
    fun t ptr tpc top tg nil done => ?_
  dsimp only at answer
  rw [answer] at done
  have place : (StackArea.callee ⟨base old, depth, 392⟩ 296 (depth - 296) 688).sp.toNat ≤
      (dispatchBase old).toNat := handler_base_le (j := 120) rfl (by omega)
  have link := done.link
  rw [show _ + word 120 = dispatchBase old from sp] at link
  refine Served.block (handlerAdvance (reach := 256) (t := t) (h := ⟨_, r, m1⟩)
    (cost := H.charge 1) w deep.1 script at_ (e := d)
    (by omega) apart (fun {r heap} eq mapped rsp saved access => ?_) (top.trans sp) tg nil
    done.frame.same done.grown link (fun x safe a b c => done.rest x (safe.deeper place)
      (handler_gap (j := 120) (n := 304) sp (by decide) a) b c) done.header) ?_
  · rw [tpc]
    exact leavePlainEqual mapped env.dispatch.2.1 rsp saved (by decide) access
  rintro u ⟨mem, adv⟩
  refine next u ptr _ rfl adv (fun yes => ?_) (mem ▸ done.item)
  obtain ⟨object, fresh, one⟩ := done.object yes
  have zero (x : Word) : x + word 0 = x := BitVec.add_zero x
  have free : ∀ i, i < 1 → ¬H.live m1 (ptr + word i) := fun i hi => by
    obtain rfl : i = 0 := by omega
    rwa [zero]
  rw [mem]
  exact ⟨.fresh w1.frame object.read object.write free fun i hi => (object.safe.2 i hi).live, one,
    w1.engine.miss free, w1.items.miss free⟩

end BtcLean.Impl.ISA.RV64.ScriptHash
