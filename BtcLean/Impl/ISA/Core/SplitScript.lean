import BtcLean.Impl.ISA.Core.SequenceScript
import BtcLean.Script.Token

/-!
  # A shared scriptSig prevector for the two Core callers

  The unlocking script has its own external storage below the
  locking object at 0x3000. The remaining 3,840 bytes of its page
  hold two maximum-size pushes with room for all length fields.

  Checked claims:
  * The observed size and external bytes are those of the original script.
  * Installation leaves all memory outside the designated page intact.
-/

namespace BtcLean.Impl.ISA.Core.SplitScript

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment)

variable {op : UInt8} {tail bytes : List UInt8} {token : Script.Token}
  {a : Word} {n : Nat}

/-- The scriptSig data follow its 32-byte object at a separate address. -/
def src : Word := 0x2100

private def parts (bytes : List UInt8) : List Segment :=
  [.field 0x2000 src, .field 0x2008 (word bytes.length),
    .field 0x201c (word (bytes.length + 29)), .image src (bytes.map UInt8.toBitVec).toArray]

/-- Replace the page containing the original empty script object. -/
def install (m : Memory) (bytes : List UInt8) : Memory :=
  fun x => if (x - 0x2000).toNat < 4096 then Segment.load (parts bytes) x else m x

/-- An interval lying entirely outside the scriptSig page is disjoint from it. -/
theorem apart (ok : a.toNat + n ≤ 2 ^ 64 ∧ (a.toNat + n ≤ 0x2000 ∨ 0x3000 ≤ a.toNat)) :
    DisjointRead 0x2000 4096 a n :=
  RV64.EngineWitness.separate (by decide) ok.1 ok.2.symm

/-- A single complete legal data push has at most five bytes of overhead. -/
theorem single (parse : Script.Token.read op tail = some (token, []))
    (bound : token.data.length ≤ 520) : (op :: tail).length ≤ 525 := by
  have count := (Script.Token.read_consumes parse).2.2.2
  rw [← count, List.length_nil, Nat.add_zero, Script.Token.byteSize, Script.Token.lengthFieldSize]
  split_ifs <;> omega

/-- The original caller frame and all other pages are unchanged. -/
theorem frame (m : Memory) (bytes : List UInt8) : Framed m (install m bytes) 0x2000 4096 := by
  intro a n clear
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => clear j (by omega))]
    rw [install, ite_eq_right (Nat.not_lt.mpr (clear n (by omega)))]

private theorem field (m : Memory) (bytes : List UInt8)
    (fit : ∀ j, j < n → (a + word j - 0x2000).toNat < 4096) :
    readLE (install m bytes) a n = readLE (Segment.load (parts bytes)) a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => fit j (by omega))]
    rw [install, ite_eq_left (fit n (by omega))]

/-- Any script that fits in the page after the 256-byte object
region is stored at the advertised external address. -/
theorem scriptsInPage (m : Memory) (small : bytes.length ≤ 3840) :
    Storage (install m bytes) 0x2000 src bytes.length ∧
    ScriptRange (install m bytes) src (src + word bytes.length) bytes := by
  have ok : Segment.ordered 0 (parts bytes) = true := by
    simp only [parts, Segment.ordered, Segment.field, Segment.image, List.size_toArray,
      List.length_map, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by decide, by decide, by decide, ⟨by decide, ?_⟩, trivial⟩
    change 0x2100 + bytes.length ≤ 2 ^ 64
    omega
  refine ⟨.inr ⟨?_, ?_⟩, ?_⟩
  · exact (field m bytes (by decide)).trans
      (SequenceScript.readSize (i := 2) ok rfl (by omega))
  · exact (field m bytes (by decide)).trans (Segment.readField (i := 0) ok rfl)
  apply (SequenceScript.script (bytes := bytes) (base := src) (i := 3) ok rfl
    (by omega) (by decide)).after
  intro i hi
  have fit : (src + word i - 0x2000).toNat < 4096 := by
    rw [BitVec.toNat_sub, BitVec.toNat_add, word, BitVec.toNat_ofNat]
    have start : src.toNat = 0x2100 := rfl
    have page : (0x2000 : Word).toNat = 0x2000 := rfl
    omega
  exact ite_eq_left fit

/-- The biased prevector size selects the script's external pointer and
the represented range contains the selected bytes up to its exact end. -/
theorem scripts (m : Memory) (small : bytes.length ≤ 525) :
    Storage (install m bytes) 0x2000 src bytes.length ∧
    ScriptRange (install m bytes) src (src + word bytes.length) bytes :=
  scriptsInPage m (small.trans (by decide))

end BtcLean.Impl.ISA.Core.SplitScript
