import BtcLean.Impl.ISA.TokenSliceRoom
import BtcLean.Impl.ISA.X86.ExecuteReadyDup
import BtcLean.Impl.ISA.X86.PayToHashAdopt

/-!
  # The next opcode, data pushes and OP_DUP in a P2SH spend on x86-64

  Checked claims:
  * After an opcode before the end of the script the loop calls Step again, with
    the same items on the stack.
  * A data push adds its bytes as the top item.
  * OP_DUP adds the top item once more.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute (World Site Cursor Since Passed Ready PushItem)

variable {p : Permissions} {H : GoHeap} {cost : Nat} {I : Word → Prop} {m : Memory} {k : Site}
  {c : Cursor} {s t : State} {xs : List (List UInt8)} {token : Script.Token} {rest top : List UInt8}

/-- The loop calls Step at the opcode which the cursor names. -/
def Came (p : Permissions) (H : GoHeap) (I : Word → Prop) (k : Site) (c : Cursor)
    (xs : List (List UInt8)) (cost : Nat) (m : Memory) (t : State) : Prop :=
  ∃ J, Ready p H J k c t ∧ On p J k c xs t.mem ∧ Trail p H k.vm I J cost m t.mem

/-- The loop goes on with the next opcode. -/
theorem Went.next (h : Went p H I k c xs cost m t) (some' : 0 < xs.length)
    (few : xs.length ≤ 1000) (bound : c.bytes.length ≤ 10000) (more : c.pos < c.bytes.length)
    (valid : Spend.Parses (c.bytes.drop c.pos)) :
    CheckedArrives p t (Came p H I k { c with ordinal := c.ordinal + 1 } xs cost m) := by
  obtain ⟨J, passed, on, trail⟩ := h
  refine arrives_mono (passed.next (by rw [on.1]; exact some') (by rw [on.1]; exact few) bound more
    valid) fun u ⟨ready, since⟩ => ⟨J, ready, ⟨on.1, ?_⟩, trail.trans since.trail⟩
  exact on.2.after (fun _ mem => mem) since.frame.same fun off n fits =>
    since.slots off n (by rw [on.1]; exact fits)

/-- The loop runs a data push. -/
theorem push_step (h : Ready p H I k c t) (on : On p I k c xs t.mem) (few : xs.length < 1003)
    (bound : c.bytes.length ≤ 10000)
    (read : Script.Token.read (c.bytes[c.pos]'h.step.remaining.1) (c.bytes.drop (c.pos + 1)) =
      some (token, rest))
    (push : (1 ≤ token.opcode.toNat ∧ token.opcode.toNat ≤ 78) ∨ token = ⟨0, []⟩)
    (limit : token.data.length ≤ 520) (script : Span I c.data c.bytes.length) :
    CheckedArrives p t (Went p H I k
      { c with pos := c.pos + token.byteSize, items := xs.length + 1 } (xs ++ [token.data]) 0
      t.mem) := by
  have size := on.1
  refine arrives_mono (h.push (by omega) bound read push limit) fun u ⟨passed, since, item⟩ => ?_
  rw [size] at passed item since
  have stack : Stack p I k.main xs u.mem :=
    on.2.after (fun _ mem => mem) since.frame.same since.slots
  refine ⟨I, passed, ⟨by simp, stack.push ?_⟩, since.trail⟩
  have within : c.pos + token.byteSize ≤ c.cap.toNat := by
    have eat := (Script.Token.read_consumes read).2.2.2
    have more := h.step.remaining.1
    have fits := h.script.fits
    rw [List.length_cons, List.length_drop] at eat
    omega
  have cap := Tokenizer.slice_room push within h.script.limit
  refine ⟨_, _, ?_, cap, ?_, ?_, item.contents⟩
  · exact item.header
  · rcases Nat.eq_zero_or_pos token.data.length with none | some
    · rw [none]
      exact ⟨by omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · exact (item.readable some).mono fun _ r => r.2
  · rcases Nat.eq_zero_or_pos token.data.length with none | some
    · rw [none]
      exact ⟨by omega, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    · obtain ⟨first, at_, fits⟩ := item.source some
      rw [at_]
      exact script.field first _ fits

/-- The loop runs OP_DUP. -/
theorem dup_step (h : Ready p H I k c t) (on : On p I k c (xs ++ [top]) t.mem)
    (helper : Linked p I t.mem (btcdAMD64DupNBase, btcdAMD64DupN)) (few : xs.length < 1000)
    (bound : c.bytes.length ≤ 10000) (charge : c.count < 201)
    (op : c.bytes[c.pos]'h.step.remaining.1 = 118) :
    CheckedArrives p t (Went p H I k
      { c with pos := c.pos + 1, items := xs.length + 2, count := c.count + 1 }
      (xs ++ [top, top]) 0 t.mem) := by
  obtain ⟨ptr, room, header, cap, read, span, stored⟩ := on.2.top
  refine arrives_mono (h.dup (d := xs.length) (by simpa using on.1) header helper bound charge
    (by omega) op) fun u ⟨passed, since, copy⟩ => ⟨I, passed, ⟨by simp, ?_⟩, since.trail⟩
  have stack : Stack p I k.main (xs ++ [top]) u.mem :=
    on.2.after (fun _ mem => mem) since.frame.same fun off n fits =>
      since.slots off n (by simpa using fits)
  rw [show xs ++ [top, top] = (xs ++ [top]) ++ [top] by simp]
  refine stack.push ⟨ptr, room, by simpa using copy, cap, read, span, fun i hi => ?_⟩
  exact (since.frame.same _ (span.2 i hi)).trans (stored i hi)

end BtcLean.Impl.ISA.X86.PayToHash
