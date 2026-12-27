import BtcLean.Impl.ISA.X86.SigHashesBodyTools
import BtcLean.Impl.ISA.X86.SigHashesExtra
import BtcLean.Impl.ISA.X86.SigHashesInputs
import BtcLean.Impl.ISA.X86.SigHashesMoves

/-!
  # The three parts of newTxSigHashes on x86-64

  After the scan newTxSigHashes always computes three hashes. The version 0
  rules need three double hashes, and the Taproot rules need two more hashes.
  This module follows each part with its calls.

  Checked claims:
  * The first part writes the hashes of the outpoints, the sequence numbers and
    the outputs.
  * The second part writes the double hashes if the flag for the version 0 rules
    is set.
  * The third part writes the hashes of the amounts and the scripts if the flag
    for the Taproot rules is set.
-/

namespace BtcLean.Impl.ISA.X86.SigHashes

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 : Word}
  {depth cost most e fee dear bulk off off' : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {outs : List TxOut} {known known' : Fields} {hash h1 h2 h3 : List UInt8}

/-- The known words of the result contain `hash` at the offset `off`. -/
def Knows (known : Fields) (off : Nat) (hash : List UInt8) : Prop :=
  ∃ w, (∀ f ∈ quad off w, f ∈ known) ∧ Digest w hash

/-- More known words. -/
theorem Knows.more (h : Knows known off hash) (sub : ∀ f ∈ known, f ∈ known') :
    Knows known' off hash := by
  obtain ⟨w, mem, digest⟩ := h
  exact ⟨w, fun f one => sub f (mem f one), digest⟩

/-- The hash is in the result. -/
theorem Knows.at (h : Knows known off hash) {m : Memory} (holds : Segwit.Holds m o known) :
    ShaReply.argument m (o + word off) 32 = hash := by
  obtain ⟨w, mem, digest⟩ := h
  exact digest.here fun f one => holds f (mem f one)

/-- The words of a list are known words of a longer list. -/
macro (name := knownPart) "known_part" : tactic =>
  `(tactic| (intro f mem; simp only [List.mem_append] at mem ⊢; tauto))

/-- The cost of the three hashes. -/
def baseCost (H : GoHeap) (fee ins outs : Nat) : Nat :=
  prevsCost fee ins + seqsCost fee ins + outputsCost H fee outs

/-- The first part: three hashes for every transaction. -/
theorem baseRun (tools : BodyTools p lib H I start e fee most dear bulk)
    (given : Inputs p I start tx ptr len outs most) (deep : 8 + e + 184 ≤ depth ∧ 48 ≤ e)
    (h : Filling p H sp g depth I start o (Calls btcdAMD64HashPrevOutsBase (body + 506) sp g)
      (bodyFields link tx ptr len cap o v0 v1) [] cost s) (r0 : s.regs 0 = tx)
    (room : cost + baseCost H fee (TxRead.count start (tx + 8)) (TxRead.count start (tx + 32)) ≤
      H.room start) :
    Served p lib (fun t => ∃ w1 w2 w3,
      Digest w1 (shaPrevouts (inputCommitments (TxRead.body start tx))) ∧
      Digest w2 (shaSequences (inputCommitments (TxRead.body start tx))) ∧
      Digest w3 (shaOutputs (TxRead.body start tx).outputs.val) ∧
      Filling p H sp g depth I start o (Runs (body + 728) sp g)
        ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
        (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1)
        (cost + baseCost H fee (TxRead.count start (tx + 8)) (TxRead.count start (tx + 32))) t ∧
      t.regs 0 = o ∧ t.regs 3 = o + 160) s := by
  have user := tools.tools.user
  have code := tools.code
  unfold baseCost at room ⊢
  have f1 := h.seat.locals.frame
  have g1 := h.seat.locals.effect.grown.room
  have run := prevsRun (tools.tools.now f1) h.run (h.lent 40 (by decide)) h.seat.locals.cached
    deep r0 (given.now f1).whole (given.now f1).points (by rw [given.inputCount f1]; omega)
  rw [given.same f1, given.inputCount f1] at run
  refine h.call run (of_decide_eq_true rfl) (by decide) fun t w1 d1 h => ?_
  refine .block (movePrevs user code h (by omega)) fun t ⟨h, r0⟩ => ?_
  have f2 := h.seat.locals.frame
  have g2 := h.seat.locals.effect.grown.room
  have run := seqsRun (tools.tools.now f2) h.run (h.lent 40 (by decide)) h.seat.locals.cached
    (by omega) r0 (given.now f2).whole (given.now f2).numbers (by rw [given.inputCount f2]; omega)
  rw [given.same f2, given.inputCount f2] at run
  refine h.call run (of_decide_eq_true rfl) (by decide) fun t w2 d2 h => ?_
  refine .block (moveSeqs user code h (by omega)) fun t ⟨h, r0⟩ => ?_
  have f3 := h.seat.locals.frame
  have g3 := h.seat.locals.effect.grown.room
  have run := outputsRun (tools.tools.now f3) h.run (h.lent 40 (by decide)) h.seat.locals.cached
    (by omega) r0 (given.now f3).whole (given.now f3).lined (given.now f3).outputs
    (by rw [given.outputCount f3]; omega)
  rw [given.same f3, given.outputCount f3] at run
  refine h.call run (of_decide_eq_true rfl) (by decide) fun t w3 d3 h => ?_
  refine .block (moveOuts user code h)
    fun t ⟨h, r0, r3⟩ => .done ⟨w1, w2, w3, d1, d2, d3, ?_, r0, r3⟩
  rwa [← Nat.add_assoc, ← Nat.add_assoc]

/-- The second part: the double hashes for the version 0 rules. -/
theorem oldRun (tools : BodyTools p lib H I start e fee most dear bulk) (deep : 8 + e ≤ depth)
    {w1 w2 w3 : Nat → Word} (d1 : Digest w1 h1) (d2 : Digest w2 h2) (d3 : Digest w3 h3)
    (h : Filling p H sp g depth I start o (Runs (body + 728) sp g)
      ((240, 8, o + 128) :: (248, 8, o + 96) :: bodyFields link tx ptr len cap o v0 v1)
      (quad 160 w3 ++ quad 128 w2 ++ quad 96 w1) cost s) (r0 : s.regs 0 = o)
    (r3 : s.regs 3 = o + 160) :
    Served p lib (fun t => ∃ known, (∀ f ∈ quad 160 w3 ++ quad 128 w2 ++ quad 96 w1, f ∈ known) ∧
      Avoid known [(192, 64)] 256 ∧
      (v0 &&& 0xff ≠ 0 → Knows known 0 (Sha256.sha256 h1) ∧ Knows known 32 (Sha256.sha256 h2) ∧
        Knows known 64 (Sha256.sha256 h3)) ∧
      Filling p H sp g depth I start o (Runs (body + 1089) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known cost t ∧ t.regs 0 = o) s := by
  have user := tools.tools.user
  have code := tools.code
  have sha := tools.tools.sha
  have text := tools.tools.texts (btcdAMD64Sha256Base, btcdAMD64Sha256) (by simp [texts])
  by_cases old : v0 &&& 0xff = 0
  · exact .block (skipOld user code h r0 old) fun t ⟨h, r0⟩ => .done ⟨_, fun _ mem => mem,
      of_decide_eq_true rfl, fun yes => absurd old yes, h, r0⟩
  refine .block (firstSum user code h r0 r3 (by omega) old) fun t ⟨h, r0, r3, r1⟩ => ?_
  refine h.sum (off := 96) sha text deep r0 r3 r1 (by known_part) (by decide) d1
    (of_decide_eq_true rfl) fun t w4 d4 h => ?_
  refine .block (secondSum user code h (by omega)) fun t ⟨h, r0, r3, r1⟩ => ?_
  refine h.sum (off := 128) sha text deep r0 r3 r1 (by known_part) (by decide) d2
    (of_decide_eq_true rfl) fun t w5 d5 h => ?_
  refine .block (thirdSum user code h (by omega)) fun t ⟨h, r0, r3, r1⟩ => ?_
  refine h.sum (off := 160) sha text deep r0 r3 r1 (by known_part) (by decide) d3
    (of_decide_eq_true rfl) fun t w6 d6 h => ?_
  refine .block (lastDouble user code h) fun t ⟨h, r0⟩ => .done ⟨_, by known_part,
    of_decide_eq_true rfl, fun _ => ⟨⟨w4, by known_part, d4⟩, ⟨w5, by known_part, d5⟩,
      ⟨w6, by known_part, d6⟩⟩, h, r0⟩

/-- The cost of the two hashes for the Taproot rules. A call for a spent script costs `dear`. -/
def extraCost (H : GoHeap) (fee dear n : Nat) : Nat :=
  (H.charge 40 + n * fee) + (H.charge 40 + n * dear)

/-- The function looks at all spent outputs. -/
theorem checkTurns {k : Nat} {s : State} (user : Canonical p)
    (code : Linked p I start (body, btcdAMD64NewTxSigHashesBody))
    (given : ScanInputs p I start tx ptr len outs most)
    (h : Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known cost
      tx ptr len k s) (le : k ≤ outs.length) :
    Served p lib (Checking p H sp g depth I start o (bodyFields link tx ptr len cap o v0 v1) known
      cost tx ptr len outs.length) s := by
  have few := given.few
  have size := given.size
  have length : len.toNat = outs.length := by
    rw [given.len]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases lt : k < outs.length
  · exact .block (checkTurn user code h (by omega) (by omega) (given.spent.cell lt)
      (given.spent.row k lt).some) fun t again => checkTurns user code given again lt
  obtain rfl : k = outs.length := by omega
  exact .done h
termination_by outs.length - k
decreasing_by omega

/-- The third part: the two hashes for the Taproot rules. -/
theorem newRun (tools : BodyTools p lib H I start e fee most dear bulk)
    (given : Inputs p I start tx ptr len outs most)
    (scripts : (encodeElems (outs.map TxOut.scriptPubKey)).length ≤ bulk)
    (deep : 8 + e + 136 ≤ depth ∧ 8 ≤ e)
    (h : Filling p H sp g depth I start o (Runs (body + 1089) sp g)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r0 : s.regs 0 = o)
    (free : Avoid known [(192, 64)] 256)
    (room : cost + extraCost H fee dear outs.length ≤ H.room start) :
    Served p lib (fun t => ∃ known', (∀ f ∈ known, f ∈ known') ∧
      (v1 &&& 0xff ≠ 0 → Knows known' 192 (shaScriptPubKeys outs) ∧
        Knows known' 224 (shaAmounts outs)) ∧
      Filling p H sp g depth I start o (Runs (body + 1138) sp g)
        (bodyFields link tx ptr len cap o v0 v1) known'
        (cost + extraCost H fee dear outs.length) t ∧
      t.regs 0 = o) s := by
  have user := tools.tools.user
  have code := tools.code
  unfold extraCost at room ⊢
  have few := given.whole.inputs
  have size := given.size
  have length : len.toNat = outs.length := by
    rw [given.len]
    exact Nat.mod_eq_of_lt (by omega)
  have count : readLE start (tx + 16) 8 = len := by
    rw [given.len, size, ← Wire.Tx.count_word, BitVec.add_assoc]
    rfl
  have cell : Span (fun x => p.readable x ∧ I x) (tx + 16) 8 :=
    given.whole.spans.header.field 16 8 (by decide)
  by_cases new : v1 &&& 0xff = 0
  · exact .block (skipExtra user code h r0 new) fun t ⟨h, r0⟩ => .done ⟨known, fun _ mem => mem,
      fun yes => absurd new yes, h.spend (Nat.le_add_right _ _), r0⟩
  refine .block (startExtra user code h new cell count) fun t h => ?_
  refine (checkTurns user code given.scan h (Nat.zero_le _)).bind fun t h => ?_
  refine Served.block (checkEnd user code h given.len.symm (by omega)) fun t ⟨h, r0, r3, r1⟩ => ?_
  have f1 := h.seat.locals.frame
  have g1 := h.seat.locals.effect.grown.room
  have now := given.now f1
  refine h.call (amountsRun (tools.tools.now f1) h.run (h.lent 64 (by decide)) h.seat.locals.cached
    deep r0 r3 r1 cell ((f1.read (cell.mono fun _ h => h.2)).trans count) now.spent
    ⟨length, length, by omega⟩ now.amounts (by omega)) (of_decide_eq_true rfl) (by decide)
    fun t w1 d1 h => ?_
  refine .block (moveAmounts user code h free (by omega)) fun t ⟨h, r0, r3, r1⟩ => ?_
  have f2 := h.seat.locals.frame
  have g2 := h.seat.locals.effect.grown.room
  have now := given.now f2
  refine h.call (scriptsRun (tools.wide.now f2) h.run (h.lent 64 (by decide)) h.seat.locals.cached
    (by omega) r0 r3 r1 cell ((f2.read (cell.mono fun _ h => h.2)).trans count) now.spent
    ⟨length, length, by omega⟩ scripts (by omega)) (of_decide_eq_true rfl) (by decide)
    fun t w2 d2 h => ?_
  refine .block (moveScripts user code h free) fun t ⟨h, r0⟩ => .done
    ⟨quad 192 w2 ++ (quad 224 w1 ++ known), by known_part,
      fun _ => ⟨⟨w2, by known_part, d2⟩, ⟨w1, by known_part, d1⟩⟩, ?_, r0⟩
  rwa [← Nat.add_assoc]

end BtcLean.Impl.ISA.X86.SigHashes
