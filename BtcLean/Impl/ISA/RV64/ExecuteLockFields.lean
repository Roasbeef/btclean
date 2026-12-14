import BtcLean.Impl.ISA.RV64.ExecuteSwitchState

/-!
  # Protected RV64 engine fields through the script switch

  Checked claims:
  * Reads outside active counters, stack depth and the tokenizer are preserved.
  * Each push keeps these reads in the engine and both script headers.
  * The same fields survive the actual DropN call and reset.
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

/-- The two constructor objects outside the mutable fields of Step. -/
def LockRead (vm pair a : Word) (n : Nat) : Prop :=
  ((∃ j : Nat, j + n ≤ 440 ∧ a = vm + word j) ∨
    (∃ j : Nat, j + n ≤ 48 ∧ a = pair + word j)) ∧
  DisjointRead (vm + 152) 8 a n ∧ DisjointRead (vm + 160) 8 a n ∧
  DisjointRead (vm + 168) 8 a n ∧ DisjointRead (vm + 176) 88 a n ∧
  DisjointRead (vm + 296) 8 a n ∧ DisjointRead (vm + 376) 8 a n

/-- The immutable parts of both constructor objects retain their bytes. -/
def LockFields (vm pair : Word) (m heap : Memory) : Prop :=
  ∀ a n, LockRead vm pair a n → readLE heap a n = readLE m a n

/-- Two successive field preservations agree with the original memory. -/
theorem LockFields.trans (h : LockFields vm pair m heap) (next : LockFields vm pair heap out) :
    LockFields vm pair m out :=
  fun a n read => (next a n read).trans (h a n read)

/-- A store range disjoint from both objects misses every protected read. -/
theorem LockRead.apart (h : LockRead vm pair a n)
    (obj : DisjointRead x k vm 440) (array : DisjointRead x k pair 48) :
    DisjointRead x k a n := by
  rcases h.1 with ⟨j, fit, rfl⟩ | ⟨j, fit, rfl⟩
  · exact obj.field j n fit
  exact array.field j n fit

/-- A service retaining the two objects also retains these reads. -/
theorem LockRead.held (h : LockRead vm pair a n)
    (obj : Span protect vm 440) (array : Span protect pair 48) : Span protect a n := by
  rcases h.1 with ⟨j, fit, rfl⟩ | ⟨j, fit, rfl⟩
  · exact obj.field j n fit
  exact array.field j n fit

/-- The entry stores, tokenizer updates and the pushed slot all miss
the protected fields of the same engine and script pair. -/
theorem AfterPush.lockFields {initial : Memory}
    (done : AfterPush heap (dispatchBase old) vm main (r 27) data d 1003 pos n token t)
    (effects : ReadEffects out heap (base old) vm)
    (stored : ∀ a k, DisjointRead (base old) 296 a k → DisjointRead (vm + 160) 8 a k →
      readLE out a k = readLE initial a k)
    (success : Success p live old vm pair m r script len sigCap main alt s)
    (h : PushStack p (dispatchBase old) vm main d 1003)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48)
    (away : DisjointRead (dispatchBase old) 136 pair 48) :
    LockFields vm pair initial t.mem := by
  intro a k read
  have ⟨_, _, ord, _, tok, depth, _⟩ := read
  have fitsSlot : 24 * d + 24 ≤ 24 * 1003 := by have := h.space; omega
  have slot : DisjointRead (StackPush.slot main d) 24 pair 48 := by
    have whole := success.2.2.2.2.2.2.2.1.apart (returnedFrame success).array.protectedSpan
    simpa [StackPush.slot, word] using whole.storeField (24 * d) 24 fitsSlot
  have stack := read.apart (separate clear).1 (separate clearPair).1
  have link := read.apart (separate clear).2 (separate clearPair).2
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  rw [mem]
  exact (afterPayload_read (read.apart h.clear (pushApart away clearPair))
      depth (read.apart h.slot.2.2.2.1 slot) _ _ _ _).trans
    ((effects.keep stack link tok).trans (stored _ _ stack ord))

/-- The suspended caller and both constructor objects are outside the DropN scratch. -/
theorem LockFields.dropped {next : Word} (h : LockFields vm pair m heap)
    (req : Dropped protect (storeLE 8 heap (vm + 160) next) (dropBase old) g t)
    (regions : DropLive live protect old vm main) (headers : Span protect pair 48)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48) :
    LockFields vm pair m t.mem := by
  intro a k read
  have gap := read.apart clear.2.1 clearPair.2.1
  exact (req.2.2.2.2.2.2.2 _ _ (read.held regions.engine headers)
    (gap.storeField 72 56 (by decide))).trans
      ((read.2.2.1.read_store _ _).trans (h a k read))

/-- The two counter resets, index change and fresh tokenizer preserve
the transaction and script fields from the original constructor. -/
theorem LockFields.switched (h : LockFields vm pair m heap)
    (clear : Clear old vm 440) (clearPair : Clear old pair 48) (data len cap : Word) :
    LockFields vm pair m (Execute.switched heap (base old) vm data len cap) := by
  intro a k read
  have stack := read.apart (separate clear).1 (separate clearPair).1
  have ⟨_, idx, ord, sep, tok, _, count⟩ := read
  refine (installed_only _ _ _ _ _ tok).trans ((readyTemporary_framed _ _ _ _ _ _ _
    (stack.storeField 120 88 (by decide))).trans ?_)
  rw [switchedFields, resetCounters, sep.read_store, idx.read_store, ord.read_store,
    count.read_store]
  exact h _ _ read

end BtcLean.Impl.ISA.RV64.Execute
