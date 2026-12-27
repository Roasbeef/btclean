import BtcLean.Impl.ISA.RV64.Chain.HeldScript
import BtcLean.Impl.ISA.RV64.Chain.HeldVector
import BtcLean.Impl.ISA.RV64.Chain.InputSigOps.Saved
import BtcLean.Impl.ISA.RV64.Chain.TempPlace

/-!
# The blocks of Core's witness count for an input

At the end `CountWitnessSigOps` may have three blocks: the program, the data of the
last push and the bytes of the script that it built from them.

Checked claims:

* `TempPlace.held`: a script that the program built is a script in memory that
  is in use.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data heapLibrary)
open BtcLean.Script
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {r u : Nat → Word}
  {a b b' cell d s : Word} {c c' spent : Nat} {S : Word × Nat} {sig lock data program : List UInt8}
  {witness : List (List UInt8)} {flags : Flags} {m heap : Memory}

/-- A script that the program built is a script in memory that is in use. -/
theorem TempPlace.held {T : List (Word × Nat)} (h : TempPlace p H S m a data.length d heap)
    (object : Owned p.readable p.writable 8 (a, 32)) (since : Since H [] T c m heap)
    (script : TempScript p H a data d heap) (small : data.length < 2 ^ 30) :
    HeldScript p H a data d heap where
  object := object.toShown
  objectTaken := taken_part (since.owned h.taken) h.inside
  text := h.own.toShown
  textTaken := h.used since
  small := small
  wrap := h.wrap
  place := by
    have size := script.size
    rcases h.place with ⟨short, rfl⟩ | ⟨long, _, ptr, _⟩
    · rw [ite_eq_left short] at size
      exact .inl ⟨size, short, rfl⟩
    · rw [ite_eq_right (by omega)] at size
      exact .inr ⟨size, ptr⟩
  same := script.same

/-- The function has its two vectors and the script that it built. -/
structure InputHeld (p : Permissions) (lib : Library) (H : Heap (Data p)) (cell : Word)
    (r : Nat → Word) (m : Memory) (spent : Nat) (program data : List UInt8) (b' : Word) (c' : Nat)
    (b : Word) (c : Nat) (d : Word) (u : Nat → Word) (heap : Memory) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 208#64
  /-- The address of the guard. -/
  u18 : u 18 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r
  /-- The frame. -/
  saved : InputSaved p lib cell r heap
  /-- The vector for the program. -/
  held : HeldVector p H (r 2 - 4416#64, 4416) (r 2 - 184#64) m spent program b' c' heap
  /-- The vector for the pushed data. -/
  pushed : ByteVector p H (r 2 - 160#64) data b c heap
  /-- Its block was not in use at the start. -/
  fresh : Unused H m (b, c)
  /-- The place of the script. -/
  place : TempPlace p H (r 2 - 4416#64, 4416) m (r 2 - 136#64) data.length d heap
  /-- The size field of the script. -/
  size : readLE heap (r 2 - 108#64) 4 =
    BitVec.ofNat 64 (if data.length ≤ 28 then data.length else data.length + 29)
  /-- The script is apart from the block of the data. -/
  offData : Apart (d, data.length) (b, c)
  /-- The block of the program is apart from the block of the data. -/
  offBlock : Apart (b', c') (b, c)
  /-- It is apart from the script. -/
  offPlace : Apart (b', c') (d, data.length)

end BtcLean.Impl.ISA.RV64.Chain
