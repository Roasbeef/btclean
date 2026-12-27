import BtcLean.Impl.ISA.RV64.SigHashesBodyTools
import BtcLean.Impl.ISA.RV64.SigHashesExtra
import BtcLean.Impl.ISA.RV64.SigHashesInputs
import BtcLean.Impl.ISA.RV64.SigHashesMoves

/-!
  # The three parts of newTxSigHashes on RV64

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

namespace BtcLean.Impl.ISA.RV64.SigHashes

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SigHashes
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Taproot
open BtcLean.Script.Sighash BtcLean.Script.Sighash.Taproot BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link tx ptr len cap o v0 v1 : Word}
  {depth cost most e fee off off' : Nat} {I : Word → Prop} {start : Memory} {s : State}
  {outs : List TxOut} {known : Fields} {hash h1 h2 h3 : List UInt8}

/-- The cost of the three hashes. -/
def baseCost (H : GoHeap) (fee ins outs : Nat) : Nat :=
  prevsCost fee ins + seqsCost fee ins + outputsCost H fee outs

/-- The first part: three hashes for every transaction. -/
theorem baseRun (tools : BodyTools p lib H I start e fee most)
    (given : Inputs p I start tx ptr len outs most) (deep : e + 176 ≤ depth ∧ 40 ≤ e)
    (h : Filling p H sp g depth I start o btcdRV64HashPrevOutsBase
      (bodyFields link tx ptr len cap o v0 v1) [] cost s) (r1 : s.regs 1 = body + 444)
    (r10 : s.regs 10 = tx)
    (room : cost + baseCost H fee (TxRead.count start (tx + 8)) (TxRead.count start (tx + 32)) ≤
      H.room start) :
    Served p lib (fun t => ∃ w1 w2 w3,
      Digest w1 (shaPrevouts (inputCommitments (TxRead.body start tx))) ∧
      Digest w2 (shaSequences (inputCommitments (TxRead.body start tx))) ∧
      Digest w3 (shaOutputs (TxRead.body start tx).outputs.val) ∧
      Filling p H sp g depth I start o (body + 966) (baseFields link tx ptr len cap o v0 v1)
        (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1))
        (cost + baseCost H fee (TxRead.count start (tx + 8)) (TxRead.count start (tx + 32))) t ∧
      t.regs 10 = o) s := by
  have code := tools.code
  unfold baseCost at room ⊢
  have f1 := h.seat.locals.frame
  have g1 := h.seat.locals.effect.grown.room
  have run := prevsRun (tools.tools.now f1) h.pc (h.lent 48 (by decide)) h.seat.locals.cached
    deep (by rw [r1]; decide) r10 (given.now f1).whole (given.now f1).points
    (by rw [given.inputCount f1]; omega)
  rw [given.same f1, given.inputCount f1] at run
  refine h.call r1 run (of_decide_eq_true rfl) (by decide) (by decide) fun t w1 d1 h => ?_
  refine .block (movePrevs code h) fun t ⟨h, r10, r1⟩ => ?_
  have f2 := h.seat.locals.frame
  have g2 := h.seat.locals.effect.grown.room
  have run := seqsRun (tools.tools.now f2) h.pc (h.lent 48 (by decide)) h.seat.locals.cached
    (by omega) (by rw [r1]; decide) r10 (given.now f2).whole (given.now f2).numbers
    (by rw [given.inputCount f2]; omega)
  rw [given.same f2, given.inputCount f2] at run
  refine h.call r1 run (of_decide_eq_true rfl) (by decide) (by decide) fun t w2 d2 h => ?_
  refine .block (moveSeqs code h) fun t ⟨h, r10, r1⟩ => ?_
  have f3 := h.seat.locals.frame
  have g3 := h.seat.locals.effect.grown.room
  have run := outputsRun (tools.tools.now f3) h.pc (h.lent 48 (by decide)) h.seat.locals.cached
    (by omega) (by rw [r1]; decide) r10 (given.now f3).whole (given.now f3).outputs
    (by rw [given.outputCount f3]; omega)
  rw [given.same f3, given.outputCount f3] at run
  refine h.call r1 run (of_decide_eq_true rfl) (by decide) (by decide) fun t w3 d3 h => ?_
  refine .block (moveOuts code h) fun t ⟨h, r10⟩ => .done ⟨w1, w2, w3, d1, d2, d3, ?_, r10⟩
  rwa [← Nat.add_assoc, ← Nat.add_assoc]

/-- The second part: the double hashes for the version 0 rules. -/
theorem oldRun (tools : BodyTools p lib H I start e fee most) (deep : e ≤ depth)
    {w1 w2 w3 : Nat → Word} (d1 : Digest w1 h1) (d2 : Digest w2 h2) (d3 : Digest w3 h3)
    (h : Filling p H sp g depth I start o (body + 966) (baseFields link tx ptr len cap o v0 v1)
      (quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1)) cost s) (r10 : s.regs 10 = o) :
    Served p lib (fun t => ∃ known,
      (∀ f ∈ quad 160 w3 ++ (quad 128 w2 ++ quad 96 w1), f ∈ known) ∧
      Avoid known [(192, 64)] 256 ∧
      (v0 &&& 0xff ≠ 0 → Knows known 0 (Sha256.sha256 h1) ∧ Knows known 32 (Sha256.sha256 h2) ∧
        Knows known 64 (Sha256.sha256 h3)) ∧
      Filling p H sp g depth I start o (body + 1762)
        (bodyFields link tx ptr len cap o v0 v1) known cost t ∧ t.regs 10 = o) s := by
  have code := tools.code
  by_cases old : v0 &&& 0xff = 0
  · exact .block (skipOld code h r10 old) fun t ⟨h, r10⟩ => .done ⟨_, fun _ mem => mem,
      of_decide_eq_true rfl, fun yes => absurd old yes, h, r10⟩
  refine .block (firstSum code h r10 old) fun t ⟨h, r1, r10, r11, r12⟩ => ?_
  refine h.sum (off := 96) tools.tools deep r1 (by decide) r10 r11 r12 (by part_of_known)
    (by decide) d1 (of_decide_eq_true rfl) fun t w4 d4 h => ?_
  refine .block (secondSum code h) fun t ⟨h, r1, r10, r11, r12⟩ => ?_
  refine h.sum (off := 128) tools.tools deep r1 (by decide) r10 r11 r12 (by part_of_known)
    (by decide) d2 (of_decide_eq_true rfl) fun t w5 d5 h => ?_
  refine .block (thirdSum code h) fun t ⟨h, r1, r10, r11, r12⟩ => ?_
  refine h.sum (off := 160) tools.tools deep r1 (by decide) r10 r11 r12 (by part_of_known)
    (by decide) d3 (of_decide_eq_true rfl) fun t w6 d6 h => ?_
  refine .block (lastDouble code h) fun t ⟨h, r10⟩ => .done ⟨_, by part_of_known,
    of_decide_eq_true rfl, fun _ => ⟨⟨w4, by part_of_known, d4⟩, ⟨w5, by part_of_known, d5⟩,
      ⟨w6, by part_of_known, d6⟩⟩, h, r10⟩

/-- The cost of the two hashes for the Taproot rules. -/
def extraCost (H : GoHeap) (fee n : Nat) : Nat :=
  (H.charge 40 + n * fee) + (H.charge 40 + n * fee)

/-- The function looks at all spent outputs. -/
theorem checkTurns {k : Nat} {s : State}
    (code : Linked p I start (body, btcdRV64NewTxSigHashesBody))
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
  · have cell := given.spent.cell lt
    exact .block (checkTurn code h (by omega) (by omega)
      ⟨⟨lined_word given.even (by omega), cell.mono fun _ h => h.1⟩, fun m frame =>
        frame.read (cell.mono fun _ h => h.2)⟩ (given.spent.row k lt).some)
      fun t again => checkTurns code given again lt
  obtain rfl : k = outs.length := by omega
  exact .done h
termination_by outs.length - k
decreasing_by omega

/-- The third part: the two hashes for the Taproot rules. -/
theorem newRun (tools : BodyTools p lib H I start e fee most)
    (given : Inputs p I start tx ptr len outs most) (deep : e + 128 ≤ depth)
    (h : Filling p H sp g depth I start o (body + 1762)
      (bodyFields link tx ptr len cap o v0 v1) known cost s) (r10 : s.regs 10 = o)
    (free : Avoid known [(192, 64)] 256)
    (room : cost + extraCost H fee outs.length ≤ H.room start) :
    Served p lib (fun t => ∃ known', (∀ f ∈ known, f ∈ known') ∧
      (v1 &&& 0xff ≠ 0 → Knows known' 192 (shaScriptPubKeys outs) ∧
        Knows known' 224 (shaAmounts outs)) ∧
      Filling p H sp g depth I start o (body + 1794)
        (bodyFields link tx ptr len cap o v0 v1) known' (cost + extraCost H fee outs.length) t ∧
      t.regs 10 = o) s := by
  have code := tools.code
  unfold extraCost at room ⊢
  have few := given.whole.inputs
  have size := given.size
  have length : len.toNat = outs.length := by
    rw [given.len]
    exact Nat.mod_eq_of_lt (by omega)
  have count : readLE start (tx + 16) 8 = len := by
    rw [given.len, size, TxRead.count, word, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      BitVec.add_assoc]
    rfl
  have number (m : Memory) (f : GoFrame p H ⟨sp, depth, 320⟩ g I start m) :
      readLE m (tx + 16) 8 = len := (given.whole.field f 16 (by decide) (by decide)).2.trans count
  by_cases new : v1 &&& 0xff = 0
  · exact .block (skipExtra code h r10 new) fun t ⟨h, r10⟩ => .done ⟨known, fun _ mem => mem,
      fun yes => absurd new yes, h.spend (Nat.le_add_right _ _), r10⟩
  refine .block (startExtra code h new given.whole count) fun t h => ?_
  refine (checkTurns code given.scan h (Nat.zero_le _)).bind fun t h => ?_
  refine Served.block (checkEnd code h given.len.symm) fun t ⟨h, r1, r10, r11, r12⟩ => ?_
  have f1 := h.seat.locals.frame
  have g1 := h.seat.locals.effect.grown.room
  have now := given.now f1
  refine h.call r1 (amountsRun (tools.tools.now f1) h.pc (h.lent 72 (by decide))
    h.seat.locals.cached deep (by rw [r1]; decide) r10 r11 r12 now.whole now.spent now.even
    ⟨by rw [number _ f1]; exact length, length, by omega⟩ now.amounts (by omega))
    (of_decide_eq_true rfl) (by decide) (by decide) fun t w1 d1 h => ?_
  refine .block (moveAmounts code h free) fun t ⟨h, r1, r10, r11, r12⟩ => ?_
  have f2 := h.seat.locals.frame
  have g2 := h.seat.locals.effect.grown.room
  have now := given.now f2
  refine h.call r1 (scriptsRun (tools.tools.now f2) h.pc (h.lent 72 (by decide))
    h.seat.locals.cached (by omega) (by rw [r1]; decide) r10 r11 r12 now.whole now.spent now.even
    ⟨by rw [number _ f2]; exact length, length, by omega⟩ now.scripts (by omega))
    (of_decide_eq_true rfl) (by decide) (by decide) fun t w2 d2 h => ?_
  refine .block (moveScripts code h free) fun t ⟨h, r10⟩ => .done
    ⟨quad 192 w2 ++ (quad 224 w1 ++ known), by part_of_known,
      fun _ => ⟨⟨w2, by part_of_known, d2⟩, ⟨w1, by part_of_known, d1⟩⟩, ?_, r10⟩
  rwa [← Nat.add_assoc]

end BtcLean.Impl.ISA.RV64.SigHashes
