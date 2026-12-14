import BtcLean.Impl.ISA.RV64.ExecuteLockFields
import BtcLean.Impl.ISA.RV64.ExecuteDupKept

/-!
  # The RV64 engine through OP_DUP

  Checked claims:
  * OP_DUP and its return retain all fixed reads and the reset separator.
  * The callee spill range must miss the two script headers.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g data : Word} {s t : State}
  {live protect : Word → Prop} {respond : State → Option State}
  {bytes rest : List UInt8} {i n d pos ordinal count : Nat} {token next : Script.Token}
  {capacity len sigCap index : Word} {step u w : State}
  {tokens : List Script.Token} {out : Memory} {pk : List UInt8}

variable {a x : Word} {k : Nat}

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

/-- The fixed read is outside the Step and parser ranges. -/
theorem FixedRead.clear (read : FixedRead vm pair a n)
    (obj : Clear old vm 440) (array : Clear old pair 48) : Clear old a n :=
  ⟨read.apart obj.1 array.1, read.apart obj.2.1 array.2.1, read.apart obj.2.2 array.2.2⟩

/-- A transition preserving each fixed read retains the constructor fields
and the new script's reset separator. -/
theorem Locked.after (h : Locked vm pair m heap)
    (keep : ∀ a n, FixedRead vm pair a n → readLE out a n = readLE heap a n) :
    Locked vm pair m out :=
  ⟨fun a n read => (keep a n (.inl read)).trans (h.1 a n read),
    (keep _ _ (.inr ⟨rfl, rfl⟩)).trans h.2⟩

/-- Updating the opcode ordinal at a Step return changes no fixed read. -/
theorem Locked.ordinalStore (h : Locked vm pair m heap) (next : Word) :
    Locked vm pair m (storeLE 8 heap (vm + 160) next) :=
  h.after fun _ _ read => read.away.1.read_store _ _

/-- The duplicate slot, nested frames and depth update preserve both
objects provided the last spill area also misses the header pair. -/
theorem Locked.dup (locked : Locked vm pair out heap)
    (keep : DupKept old vm main d heap t.mem)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48)
    (deep : DupFrame p (dispatchBase old) vm main 1003)
    (gap : DisjointRead (dupBase (dispatchBase old)) 156 pair 48) :
    Locked vm pair out t.mem := by
  have fit : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have slot : DisjointRead (StackPush.slot main d) 24 pair 48 := by
    have whole := success.2.2.2.2.2.2.2.1.apart (returnedFrame success).array.protectedSpan
    simpa [StackPush.slot, word] using whole.storeField (24 * d) 24 fit
  apply locked.after
  intro a n read
  obtain ⟨_, tok, depth, count⟩ := read.away
  exact keep a n (read.clear clear clearPair) (read.apart h.clear (pushApart away clearPair))
    (read.apart deep.clear gap) tok count depth (read.apart h.slot.2.2.2.1 slot)

end BtcLean.Impl.ISA.RV64.Execute
