import BtcLean.Impl.ISA.X86.Parse.HashInput
import BtcLean.Impl.ISA.X86.Parse.InputBatch

/-!
  # The inputs of a transaction hash on x86-64

  Checked claims:
  * `spentLoop`: the loop of `SerializeTransaction` over the inputs hashes
    them all.
  * `hashInputs`: it hashes the number of inputs and the inputs.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (InputAt Rows VectorAt add_sub_cancel_word changes_parts
  more_rows next_room next_rows offsets_ne)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l b last : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {f : Flags} {x : TxIn} {xs : List TxIn}
  {mark : Bool}

/-- The loop over the inputs. -/
theorem spentLoop (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (encodeElems (x :: xs) ++ left) mark u heap)
    (rows : Rows (user p) (InputAt (user p)) 104 b (x :: xs) m)
    (room : b.toNat + 104 * (x :: xs).length < 2 ^ 63)
    (end_ : last = b + BitVec.ofNat 64 (104 * (x :: xs).length)) (regs : SpentRegs r b last u) :
    Leads p lib ⟨coreAMD64HashTxBase + 213#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 304#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem := by
  induction xs generalizing x b u heap f fs with
  | nil =>
    refine (spentStep (left := left) sink short (by simpa [encodeElems] using s) rows.1 regs).mono
      fun t done => ?_
    obtain ⟨at_, tls, s, -⟩ := done
    rw [ite_eq_left (show last = b + 104#64 from end_)] at at_
    exact ⟨at_, tls, s⟩
  | cons y xs ih =>
    rw [encodeElems, List.append_assoc] at s
    refine (spentStep (left := encodeElems (y :: xs) ++ left) sink short s rows.1 regs).bind
      fun t done => ?_
    obtain ⟨pc, w, g, m1, fs1⟩ := t
    obtain ⟨at_, tls, s, regs⟩ := done
    rw [ite_eq_right fun eq => more_rows (by decide) room (end_.symm.trans eq)] at at_
    dsimp only at at_ tls s regs
    subst at_ tls
    refine ih s rows.2 (next_room room) (end_.trans ?_) regs
    rw [BitVec.add_assoc]
    exact next_rows

set_option maxRecDepth 65536 in
/-- The number of inputs and the inputs. -/
theorem hashInputs {ins : CountedList TxIn} (sink : HashSink p r q h 4312 m)
    (short : message.length < 2 ^ 63) (few : ins.val.length < 2 ^ 32)
    (s : HashBody p lib fs v h q r l m message (Codec.encode ins ++ left) mark u heap)
    (vector : VectorAt (user p) (InputAt (user p)) 104 (r 7) ins.val m) :
    Leads p lib ⟨coreAMD64HashTxBase + 88#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 304#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  obtain ⟨given, b, first, last, room, rows⟩ := vector
  have ⟨shown, fixed⟩ := given
  have header : Shown (reads p) 8 (r 7, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (r 7, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have first' : readLE heap (r 7) 8 = b := (given.first s.quiet 8 (by decide)).trans first
  have last' : readLE heap (r 7 + 8#64) 8 = b + BitVec.ofNat 64 (104 * ins.val.length) :=
    (given.field s.quiet 8 8 (by decide)).trans last
  have u4 := s.u4
  have u3 := s.u3
  have u12 := s.u12
  have code' := s.hashing.env.code .hashTx
  rw [show Codec.encode ins = CompactSize.encode (UInt64.ofNat ins.val.length) ++
    encodeElems ins.val from rfl, List.append_assoc] at s
  x_run code'
  refine (s.compact (n := ins.val.length) (back := 8539979#64) sink short (by region) ?flag
    ?link ?canonical ?df ?keeps (by x_fact) (by x_fact) ?length few).bind fun t done => ?_
  case flag =>
    rw [← s.flag]
    x_fact
  case link => x_fact
  case canonical =>
    unfold Canonical
    decide
  case df => simpa [Forward, put] using s.df
  case keeps =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [put]
  case length =>
    simp only [put, add_sub_cancel_word]
    exact input_count (by omega)
  obtain ⟨pc, w, g, m1, fs1⟩ := t
  obtain ⟨at_, tls, s, kept⟩ := done
  dsimp only at at_ tls s kept
  subst at_ tls
  have w12 : w 12 = r 7 := (kept 12 (by simp)).trans u12
  have first'' : readLE m1 (r 7) 8 = b := (given.first s.quiet 8 (by decide)).trans first
  have last'' : readLE m1 (r 7 + 8#64) 8 = b + BitVec.ofNat 64 (104 * ins.val.length) :=
    (given.field s.quiet 8 8 (by decide)).trans last
  have code' := s.hashing.env.code .hashTx
  x_run code'
  cases found : ins.val with
  | nil =>
    rw [found] at s
    refine leads_branch (fun _ => ?_) fun no => absurd (by simp) no
    exact .done ⟨rfl, rfl, s.moved fun j mem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [put]⟩
  | cons x xs =>
    rw [found] at s rows room
    have some : b ≠ b + BitVec.ofNat 64 (104 * (x :: xs).length) := by
      have := offsets_ne (b := b) (o := 0) (q := 104 * (x :: xs).length)
        (by rw [List.length_cons]; omega) (by rw [List.length_cons] at room ⊢; omega)
      rwa [BitVec.add_zero] at this
    refine leads_branch (fun yes => absurd yes some) fun _ => ?_
    x_run code' 213
    refine spentLoop sink short (s.moved ?same) rows room rfl ?regs
    case same =>
      intro j mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
    case regs =>
      have u4' : w 4 = r 4 - 136#64 := (s.u4 :)
      constructor
      case u14 =>
        simp only [↓readPut, u4']
        bv_omega
      case u13 =>
        simp only [↓readPut, u4']
        bv_omega
      all_goals simp only [↓readPut]

end BtcLean.Impl.ISA.X86.Parse
