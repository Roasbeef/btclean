import BtcLean.Impl.ISA.RV64.Parse.HashStack

/-!
  # The hash of the witness data in Core on RV64

  Checked claims:
  * `hashStacks`: the loop over the witness stacks.
  * `hashNoWitness`: without the flag the function skips the witness data.
  * `hashWitness`: with the flag it hashes the stacks of all inputs.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h c flag : Word} {m heap : Memory}
  {r u : Nat → Word} {message left : List UInt8} {wit : WitnessStack} {wits : List WitnessStack}
  {i n : Nat}

/-- The bytes of a witness stack. -/
def stackBytes (wit : WitnessStack) : List (List UInt8) := wit.val.map Subtype.val

/-- The loop over the witness stacks. -/
theorem hashStacks (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 32)
    (number : i + (wit :: wits).length = n) (small : c.toNat + 104 * n < 2 ^ 63)
    (s : Hashing p lib cell h r m message (encodeElems (wit :: wits) ++ left) heap)
    (rows : Rows p (StackAt p) 104 (c + BitVec.ofNat 64 (104 * i) + 80#64)
      ((wit :: wits).map stackBytes) heap)
    (given : Given p 8 (r 10, 24)) (first : readLE heap (r 10) 8 = c)
    (second : readLE heap (r 10 + 8#64) 8 = c + BitVec.ofNat 64 (104 * n))
    (regs : HashStackRegs r cell i u) (u18 : u 18 = c) :
    Leads p lib ⟨coreRV64HashTxBase + 378#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 476#64 ∧ HashStackRegs r cell n t.regs ∧
      Hashing p lib cell h r m message left t.mem := by
  induction wits generalizing wit i u heap with
  | nil =>
    obtain rfl : i + 1 = n := number
    refine (hashStack (left := left) sink short (by omega) small
      (by simpa [encodeElems] using s) rows.1 given first second regs u18).mono fun t done => ?_
    obtain ⟨at_, regs, _, s, _⟩ := done
    rw [ite_eq_right (Nat.lt_irrefl _)] at at_
    exact ⟨at_, regs, s⟩
  | cons y ys ih =>
    rw [encodeElems, List.append_assoc] at s
    simp only [List.length_cons] at number ih
    refine (hashStack (left := encodeElems (y :: ys) ++ left) sink short (by omega) small s
      rows.1 given first second regs u18).bind fun t done => ?_
    obtain ⟨pc, w, m1⟩ := t
    obtain ⟨at_, regs, w18, s, frozen⟩ := done
    rw [ite_eq_left (by omega)] at at_
    dsimp only at at_ regs w18 s frozen
    subst at_
    refine ih (by omega) s ?_ ((given.first frozen 8 (by decide)).trans first)
      ((given.field frozen 8 8 (by decide)).trans second) regs w18
    have next := rows.2.frozen frozen
    rwa [show c + BitVec.ofNat 64 (104 * i) + 80#64 + BitVec.ofNat 64 104 =
      c + BitVec.ofNat 64 (104 * (i + 1)) + 80#64 by
        rw [Nat.mul_add, BitVec.ofNat_add]; bv_omega] at next

set_option maxRecDepth 65536 in
/-- Without the flag the function skips the witness data. -/
theorem hashNoWitness (s : Hashing p lib cell h r m message left heap)
    (regs : HashRegs r cell 0#64 u) :
    Leads p lib ⟨coreRV64HashTxBase + 350#64, u, heap⟩ fun t =>
      t = ⟨coreRV64HashTxBase + 476#64, u, heap⟩ := by
  have ⟨u2, u9, u18, u19, u22, u23, kept⟩ := regs
  have code' := s.env.code .hashTx
  rv_run code' 476
  exact .done rfl

set_option maxRecDepth 65536 in
/-- With the flag the function hashes the witness stacks of all inputs. -/
theorem hashWitness {wits : List WitnessStack} (sink : HashSink p r (r 11) h 4320 m)
    (short : message.length < 2 ^ 32) (some : wits ≠ [])
    (small : c.toNat + 104 * wits.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (encodeElems wits ++ left) heap)
    (rows : Rows p (StackAt p) 104 (c + 80#64) (wits.map stackBytes) heap)
    (given : Given p 8 (r 10, 24)) (first : readLE heap (r 10) 8 = c)
    (second : readLE heap (r 10 + 8#64) 8 = c + BitVec.ofNat 64 (104 * wits.length))
    (regs : HashRegs r cell 1#64 u) :
    Leads p lib ⟨coreRV64HashTxBase + 350#64, u, heap⟩ fun t =>
      t.pc = coreRV64HashTxBase + 476#64 ∧ HashStackRegs r cell wits.length t.regs ∧
      Hashing p lib cell h r m message left t.mem := by
  have ⟨shown, fixed⟩ := given
  have ⟨u2, u9, u18, u19, u22, u23, kept⟩ := regs
  have code' := s.env.code .hashTx
  obtain ⟨wit, wits, rfl⟩ := List.exists_cons_of_ne_nil some
  have more := some_rows (n := wits.length) (step := 104) (by decide) small
  have ⟨_, _, ⟨wordShown, wordFixed, word⟩⟩ := s.env.rows.words
  rw [List.length_cons] at second
  generalize size : BitVec.ofNat 64 (104 * (wits.length + 1)) = z at more second
  rv_run code'
  rv_run code'
  rw [ite_eq_right more]
  rv_run code' 378
  subst size
  refine (hashStacks (i := 0) sink short (by simp) small s (by simpa using rows) given first second
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ (by rv_fact)).mono fun t done => done
  all_goals rv_fact

end BtcLean.Impl.ISA.RV64.Parse
