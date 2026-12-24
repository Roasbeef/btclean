import BtcLean.Impl.ISA.X86.ExecuteSwitchPreserved

/-!
  # The fixed engine fields while a locking script runs on x86-64

  Checked claims:
  * The fixed reads are the constructor's fields, both script headers and the
    reset code separator.
  * A data push and a repeated Step keep them.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.X86.NewEngine

variable {live protect : Word → Prop} {m heap out : Memory} {old vm pair main a x : Word}
  {n k : Nat}

/-- After the script switch, the reset separator also stays fixed. -/
def FixedRead (vm pair a : Word) (n : Nat) : Prop :=
  LockRead vm pair a n ∨ (a = vm + 168 ∧ n = 8)

/-- The original fixed fields and the new script's reset separator. -/
def Locked (vm pair : Word) (m heap : Memory) : Prop :=
  LockFields vm pair m heap ∧ readLE heap (vm + 168) 8 = 0

/-- A store missing both constructor objects leaves a fixed read unchanged. -/
theorem FixedRead.apart (h : FixedRead vm pair a n)
    (obj : DisjointRead x k vm 440) (array : DisjointRead x k pair 48) :
    DisjointRead x k a n := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.apart obj array
  exact obj.field 168 8 (by decide)

/-- The fixed reads lie within the externally protected objects. -/
theorem FixedRead.held (h : FixedRead vm pair a n)
    (obj : Span protect vm 440) (array : Span protect pair 48) :
    Span protect a n := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.held obj array
  exact obj.field 168 8 (by decide)

/-- A fixed read lies outside the opcode index, tokenizer, depth and charge. -/
theorem FixedRead.away (h : FixedRead vm pair a n) :
    DisjointRead (vm + 160) 8 a n ∧ DisjointRead (vm + 176) 88 a n ∧
    DisjointRead (vm + 296) 8 a n ∧ DisjointRead (vm + 376) 8 a n := by
  rcases h with ⟨_, _, ord, _, tok, depth, count⟩ | ⟨rfl, rfl⟩
  · exact ⟨ord, tok, depth, count⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact DisjointRead.atOffsets _ (by decide)

/-- A transition preserving each fixed read retains the constructor fields
and the new script's reset separator. -/
theorem Locked.after (h : Locked vm pair m heap)
    (keep : ∀ a n, FixedRead vm pair a n → readLE out a n = readLE heap a n) :
    Locked vm pair m out :=
  ⟨fun a n read => (keep a n (.inl read)).trans (h.1 a n read),
    (keep _ _ (.inr ⟨rfl, rfl⟩)).trans h.2⟩

/-- Data pushes and repeated Steps keep the fixed fields. -/
theorem Locked.pushed (h : Locked vm pair m heap)
    (writes : PushFrame (child old) vm main heap out)
    (clear : Clear old vm 440) (headers : Clear old pair 48)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (array : DisjointRead main (24 * 1003) pair 48) : Locked vm pair m out :=
  h.after fun a n read =>
    writes a n (read.apart (separate clear) (separate headers)) (read.apart apart array)
      read.away.1 read.away.2.1 read.away.2.2.1

end BtcLean.Impl.ISA.X86.Execute
