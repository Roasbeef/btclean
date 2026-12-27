import BtcLean.Impl.ISA.X86.Parse.HashStack

/-!
  # The witness data of a transaction hash on x86-64

  Checked claims:
  * `stackLoop`: the loop of `SerializeTransaction` over the witness stacks
    hashes them all.
  * `noWitness`: without the flag it skips the witness data.
  * `hashWitness`: with the flag it hashes the stacks of all inputs.
-/

namespace BtcLean.Impl.ISA.X86.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Given Rows StackAt some_rows)
open BtcLean.Impl.ISA.RV64.Parse (stackBytes)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {fs v q h l c : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {f : Flags} {wit : WitnessStack}
  {wits : List WitnessStack} {i n : Nat} {mark : Bool}

/-- The loop over the witness stacks. -/
theorem stackLoop (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 32)
    (number : i + (wit :: wits).length = n) (small : c.toNat + 104 * n < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (encodeElems (wit :: wits) ++ left) mark u heap)
    (rows : Rows (user p) (StackAt (user p)) 104 (c + BitVec.ofNat 64 (104 * i) + 80#64)
      ((wit :: wits).map stackBytes) m)
    (given : Given (user p) 8 (r 7, 24)) (first : readLE m (r 7) 8 = c)
    (second : readLE m (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n)) (regs : StackRegs i c u) :
    Leads p lib ⟨coreAMD64HashTxBase + 512#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 663#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left mark t.regs t.mem := by
  induction wits generalizing wit i u heap f fs with
  | nil =>
    obtain rfl : i + 1 = n := number
    refine (stackHash (left := left) sink short (by omega) small
      (by simpa [encodeElems] using s) rows.1 given first second regs).mono fun t done => ?_
    obtain ⟨at_, tls, s, -⟩ := done
    rw [ite_eq_right (Nat.lt_irrefl _)] at at_
    exact ⟨at_, tls, s⟩
  | cons y ys ih =>
    rw [encodeElems, List.append_assoc] at s
    simp only [List.length_cons] at number ih
    refine (stackHash (left := encodeElems (y :: ys) ++ left) sink short (by omega) small s
      rows.1 given first second regs).bind fun t done => ?_
    obtain ⟨pc, w, g, m1, fs1⟩ := t
    obtain ⟨at_, tls, s, regs⟩ := done
    rw [ite_eq_left (by omega)] at at_
    dsimp only at at_ tls s regs
    subst at_ tls
    refine ih (by omega) s ?_ regs
    have next := rows.2
    rwa [show c + BitVec.ofNat 64 (104 * i) + 80#64 + BitVec.ofNat 64 104 =
      c + BitVec.ofNat 64 (104 * (i + 1)) + 80#64 by
        rw [Nat.mul_add, BitVec.ofNat_add]; bv_omega] at next

set_option maxRecDepth 65536 in
/-- Without the flag the function skips the witness data. -/
theorem noWitness (sink : HashSink p r q h 4312 m)
    (s : HashBody p lib fs v h q r l m message left false u heap) :
    Leads p lib ⟨coreAMD64HashTxBase + 470#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 663#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left false t.regs t.mem := by
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := sink.stack
  have u4 := s.u4
  have flag : readLE heap (r 4 - 121#64) 1 = 0#64 := s.flag
  have code' := s.hashing.env.code .hashTx
  x_run code'
  exact .done ⟨rfl, rfl, s⟩

set_option maxRecDepth 65536 in
/-- With the flag the function hashes the witness stacks of all inputs. -/
theorem hashWitness (sink : HashSink p r q h 4312 m) (short : message.length < 2 ^ 32)
    (some : wits ≠ []) (small : c.toNat + 104 * wits.length < 2 ^ 63)
    (s : HashBody p lib fs v h q r l m message (encodeElems wits ++ left) true u heap)
    (rows : Rows (user p) (StackAt (user p)) 104 (c + 80#64) (wits.map stackBytes) m)
    (given : Given (user p) 8 (r 7, 24)) (first : readLE m (r 7) 8 = c)
    (second : readLE m (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * wits.length)) :
    Leads p lib ⟨coreAMD64HashTxBase + 470#64, u, f, heap, fs⟩ fun t =>
      t.pc = coreAMD64HashTxBase + 663#64 ∧ t.fsBase = fs ∧
      HashBody p lib fs v h q r l m message left true t.regs t.mem := by
  have ⟨link, df, stack, stream, target, object, one, two, three⟩ := sink
  have stack : Owned (reads p) (writes p) 16 (r 4 - 4312#64, 4320) := stack
  have u4 := s.u4
  have u12 := s.u12
  have flag : readLE heap (r 4 - 121#64) 1 = 1#64 := s.flag
  have ⟨shown, fixed⟩ := given
  have header : Shown (reads p) 8 (r 7, 24) := shown
  have gap : Apart (r 4 - 4312#64, 4320) (r 7, 24) :=
    apart_fixed fixed stack.write Part.refl Part.refl
  have first' : readLE heap (r 7) 8 = c := (given.first s.quiet 8 (by decide)).trans first
  have second' : readLE heap (r 7 + 8#64) 8 = c + BitVec.ofNat 64 (104 * wits.length) :=
    (given.field s.quiet 8 8 (by decide)).trans second
  obtain ⟨wit, wits, rfl⟩ := List.exists_cons_of_ne_nil some
  have more := some_rows (n := wits.length) (step := 104) (by decide) small
  rw [List.length_cons] at second'
  generalize size : BitVec.ofNat 64 (104 * (wits.length + 1)) = z at more second'
  have code' := s.hashing.env.code .hashTx
  x_run code'
  x_run code'
  refine leads_branch (fun yes => absurd yes more) fun _ => ?_
  x_run code' 512
  subst size
  refine stackLoop (i := 0) sink short (by simp) small (s.moved ?same) (by simpa using rows) given
    first second ?regs
  case same =>
    intro j mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp [put]
  case regs => constructor <;> simp [put]

end BtcLean.Impl.ISA.X86.Parse
