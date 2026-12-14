import BtcLean.Impl.ISA.X86.ExecuteSwitch
import BtcLean.Impl.ISA.X86.ExecuteUnlockLoop

/-!
  # Readable configuration across the btcd script switch

  Checked claims:
  * Reads in the engine prefix and the script pair that miss the
    mutable fields survive the pushes, DropN and tokenizer reset.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

/-- These are the mutable engine fields at the script switch. -/
def LockApart (vm a : Word) (n : Nat) : Prop :=
  DisjointRead (vm + 152) 8 a n ∧ DisjointRead (vm + 160) 8 a n ∧
    DisjointRead (vm + 168) 8 a n ∧ DisjointRead (vm + 176) 88 a n ∧
    DisjointRead (vm + 296) 8 a n ∧ DisjointRead (vm + 376) 8 a n

/-- A read in the engine or one of its two script headers, outside
the range of mutable execution fields. -/
def LockRead (vm pair a : Word) (n : Nat) : Prop :=
  ((∃ off : Nat, off + n ≤ 440 ∧ a = vm + word off) ∨
    (∃ off : Nat, off + n ≤ 48 ∧ a = pair + word off)) ∧
  LockApart vm a n

/-- The engine prefix, witness pointer and original header array
still have their constructor values. -/
def LockFields (vm pair : Word) (m heap : Memory) : Prop :=
  ∀ a n, LockRead vm pair a n → readLE heap a n = readLE m a n

variable {a : Word} {n : Nat}

/-- A read lies outside any buffer that misses both objects. -/
theorem LockRead.apart {x : Word} {k : Nat} (h : LockRead vm pair a n)
    (obj : DisjointRead x k vm 440) (array : DisjointRead x k pair 48) :
    DisjointRead x k a n := by
  rcases h.1 with ⟨off, fit, rfl⟩ | ⟨off, fit, rfl⟩
  · exact obj.field off n fit
  exact array.field off n fit

/-- The conversion preserves reads covered by the two protected objects. -/
theorem LockRead.held (h : LockRead vm pair a n)
    (obj : Span protect vm 440) (array : Span protect pair 48) :
    Span protect a n := by
  rcases h.1 with ⟨off, fit, rfl⟩ | ⟨off, fit, rfl⟩
  · exact obj.field off n fit
  exact array.field off n fit

/-- Resetting the counters and replacing the tokenizer preserve
reads outside the working part of the engine and the caller frame. -/
theorem AtLock.kept (lock : AtLock heap sp fs vm g data len capacity t)
    (frame : DisjointRead sp 440 a n) (exec : LockApart vm a n) :
    readLE t.mem a n = readLE heap a n := by
  obtain ⟨idx, ord, sep, tok, _, cnt⟩ := exec
  rw [lock.2.2.2.2.2.2.2.2, switched]
  refine ((frame.storeField 376 8 (by decide)).read_store _ _).trans ?_
  refine (lockCopy_framed _ _ _ _ _ tok).trans ?_
  refine (scratch_framed _ _ _ _ _ _ _ (fun i hi => le_trans (by decide) (frame i hi))).trans ?_
  rw [lockIndex, nextIndex, RV64.Execute.resetCounters,
    sep.read_store, idx.read_store, ord.read_store, cnt.read_store]

/-- The entire first script and switch preserve the constructor's
immutable fields on the very execution that entered the next Step. -/
theorem AtLock.fieldsFrom (lock : AtLock out (child old) fs vm g data len capacity t)
    (writes : PushFrame (child old) vm main m heap)
    (regions : SwitchLive live protect old vm pair main)
    (keep : ∀ a n, Span protect a n → DisjointRead (child old) 152 a n →
      DisjointRead (vm + 160) 8 a n → readLE out a n = readLE heap a n)
    (clear : Clear old vm 440) (headers : Clear old pair 48)
    (apart : DisjointRead main (24 * 1003) vm 440)
    (array : DisjointRead main (24 * 1003) pair 48) :
    LockFields vm pair m t.mem := by
  intro a n scope
  have frame := scope.apart (separate clear) (separate headers)
  have pos : DisjointRead (vm + 160) 8 a n := scope.2.2.1
  exact (lock.kept frame scope.2).trans ((keep a n
    (scope.held regions.1.engine regions.2.2) (fun i hi => le_trans (by decide) (frame i hi))
    pos).trans (writes a n frame (scope.apart apart array) pos
      scope.2.2.2.2.1 scope.2.2.2.2.2.1))

end BtcLean.Impl.ISA.X86.Execute
