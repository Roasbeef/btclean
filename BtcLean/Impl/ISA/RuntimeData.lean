import BtcLean.Impl.ISA.StringArgs
import BtcLean.Impl.ISA.ErrorValue

/-!
  # Data effects of the two Go error helpers

  The caller identifies the byte ranges the runtime must preserve.
  The string and the boxed copy must occupy readable storage outside
  those ranges. The copy also has to leave the new string intact.

  Checked claims:
  * Kept bytes preserve word loads and code mappings.
  * A result outside the kept region cannot overlap a protected field.
  * Disjoint stores preserve the message and the boxed error.
-/

namespace BtcLean.Impl.ISA.Tokenizer

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.Scan (Framed)

/-- The runtime leaves all caller-protected bytes unchanged. -/
def Keeps (protect : Word → Prop) (m out : Memory) : Prop :=
  ∀ a, protect a → out a = m a

/-- The bytes of a Go string, in address order. -/
def stringBytes (m : Memory) (ptr : Word) (n : Nat) : List (BitVec 8) :=
  List.ofFn fun i : Fin n => m (ptr + word i.val)

/-- Concatenation reads each string from the argument memory in order. -/
def message (m : Memory) (parts : List (Word × Word)) : List (BitVec 8) :=
  parts.flatMap fun s => stringBytes m s.1 s.2.toNat

/-- A non-nil readable allocation fits without wrapping and occupies
no byte of the caller's protected region. -/
def Storage (protect readable : Word → Prop) (ptr : Word) (n : Nat) : Prop :=
  ptr ≠ 0 ∧ Span readable ptr n ∧ Span (fun a => ¬protect a) ptr n

/-- The runtime returns the entire concatenation in a separate allocation. -/
def MadeString (protect readable : Word → Prop) (m out : Memory)
    (parts : List (Word × Word)) (ptr len : Word) : Prop :=
  Storage protect readable ptr len.toNat ∧ len.toNat = messageSize parts ∧
  stringBytes out ptr len.toNat = message m parts

/-- The runtime copies the three error words into a separate aligned
object, leaving the referenced string bytes intact. -/
def Boxed (protect readable : Word → Prop) (m out : Memory) (obj ptr len : Word) : Prop :=
  Storage protect readable obj 24 ∧ obj.toNat % 8 = 0 ∧
  DisjointRead obj 24 ptr len.toNat ∧ ErrorValueAt out obj ptr len ∧
  stringBytes out ptr len.toNat = stringBytes m ptr len.toNat

variable {protect readable : Word → Prop} {m out : Memory} {a p ptr len : Word}
  {n k : Nat}

/-- A runtime transition preserving an entire region preserves every
little-endian read in it. -/
theorem Keeps.read (keep : Keeps protect m out) (safe : Span protect a n) :
    readLE out a n = readLE m a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, keep _ (safe.2 n (by omega)),
      ih ⟨by have := safe.1; omega, fun i hi => safe.2 i (by omega)⟩]

/-- A protected code symbol remains mapped across the runtime call. -/
theorem Keeps.mapped {image : Array (BitVec 8)} (keep : Keeps protect m out)
    (safe : Span protect a image.size) (valid : Text.Mapped a image m) :
    Text.Mapped a image out :=
  fun i hi => (keep _ (safe.2 i hi)).trans (valid i hi)

/-- A store inside the caller's region misses a separate allocation. -/
theorem Storage.apart (alloc : Storage protect readable p k) (safe : Span protect a n) :
    DisjointRead a n p k := by
  intro i hi
  by_contra! inside
  have same := safe.2 _ inside
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm a,
    BitVec.sub_add_cancel] at same
  exact alloc.2.2.2 i hi same

/-- Stores confined to a disjoint region preserve an entire message. -/
theorem stringBytes_framed (framed : Framed m out a n) (safe : DisjointRead a n p k) :
    stringBytes out p k = stringBytes m p k := by
  unfold stringBytes
  congr 1
  funext i
  exact framed.byte safe i.isLt

/-- The boxed error still contains the same three words after disjoint writes. -/
theorem ErrorValueAt.framed (value : ErrorValueAt m p ptr len) (framed : Framed m out a n)
    (safe : DisjointRead a n p 24) : ErrorValueAt out p ptr len :=
  ⟨(framed _ _ (show DisjointRead a n p 8 from fun i hi => safe i (by omega))).trans value.1,
   (framed _ _ (safe.field 8 8 (by decide))).trans value.2.1,
   (framed _ _ (safe.field 16 8 (by decide))).trans value.2.2⟩

end BtcLean.Impl.ISA.Tokenizer
