import BtcLean.Impl.ISA.PieceCopy
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Compute
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Frame
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.HashOfHash
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Inputs
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Outputs
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.SpentAmounts
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.SpentScripts

/-!
  # The calls of `Init` on x86-64

  `Init` hashes the inputs and the outputs of the transaction once. For BIP143
  it hashes each of those three hashes again.

  Checked claims:
  * `leads_singles`: the three calls leave the single hashes in the data object.
  * `leads_doubles`: the next three calls leave the double hashes and their flag.
  * `leads_spent`: the two calls over the spent outputs leave their hashes and flag.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize (encodeElems)
open BtcLean.Script.Sighash.Taproot (shaAmounts shaScriptPubKeys)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (OutputsAt outputRanges TxAt TxFit Spells spells_across
  Singles Doubles Spent)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m mem : Memory} {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

/-- Four words copy 32 bytes. -/
private theorem spells_words {c d : Word} {bytes : List UInt8} {old new : Memory}
    (h : Spells c bytes old) (length : bytes.length = 32)
    (one : readLE new d 8 = readLE old c 8)
    (two : readLE new (d + 8#64) 8 = readLE old (c + 8#64) 8)
    (three : readLE new (d + 16#64) 8 = readLE old (c + 16#64) 8)
    (four : readLE new (d + 24#64) 8 = readLE old (c + 24#64) 8) : Spells d bytes new := by
  intro i lt
  have byte : ∀ (o : Word), readLE new (d + o) 8 = readLE old (c + o) 8 → ∀ j < 8,
      new (d + o + BitVec.ofNat 64 j) = old (c + o + BitVec.ofNat 64 j) := by
    intro o same j small
    have left := readLE_byte new (d + o) (w := 8) (i := j) (by omega) small
    have right := readLE_byte old (c + o) (w := 8) (i := j) (by omega) small
    rw [same] at left
    exact left.symm.trans right
  have split : ∀ (x : Word) (k : Nat), k ≤ i → x + BitVec.ofNat 64 i =
      x + BitVec.ofNat 64 k + BitVec.ofNat 64 (i - k) := by
    intro x k low
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have moved : new (d + BitVec.ofNat 64 i) = old (c + BitVec.ofNat 64 i) := by
    obtain low | second | third | fourth :
        i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
    · have := byte 0#64 (by rw [BitVec.add_zero, BitVec.add_zero]; exact one) i low
      rwa [BitVec.add_zero, BitVec.add_zero] at this
    · rw [split d 8 second.1, split c 8 second.1]
      exact byte _ two _ (by omega)
    · rw [split d 16 third.1, split c 16 third.1]
      exact byte _ three _ (by omega)
    · rw [split d 24 fourth.1, split c 24 fourth.1]
      exact byte _ four _ (by omega)
  exact moved.trans (h i lt)

set_option maxRecDepth 65536 in
/-- The three calls that hash the inputs and the outputs. -/
theorem leads_singles (h : InitFrame p lib H fs r b tx coins outs m) (df : Forward u)
    (u4 : u 4 = r 4 - 120#64) (u5 : u 5 = r 6) (u12 : u 12 = r 7) :
    Leads p lib ⟨coreAMD64InitDataBase + 406#64, u, g, m, fs⟩
      (Reached (coreAMD64InitDataBase + 515#64) fs fun q out =>
        Changes (initWork r) m out ∧ Singles (r 7) tx.body out ∧ Forward q ∧
          q 4 = r 4 - 120#64 ∧ q 13 = r 4 - 104#64 ∧ Keeps [3, 5, 12, 15] q u) := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have host := h.host
  have codes := h.codes
  have hasher := h.hasher
  have cover := h.cover
  have code' := codes .initData
  have inputs := h.object.inputs
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  x_run code' 515 523 539 632 839
  x_call leads_prevoutsHash host codes cover hasher (xs := tx.body.inputs.val)
    with q1 m1 c1 ⟨-, s1⟩
  have all1 : Changes (initWork r) m m1 := by region
  have h1 := h.across all1
  have code' := codes .initData
  x_run code' 515 523 539 632 839
  x_call leads_sequencesHash host codes cover hasher (xs := tx.body.inputs.val)
    with q2 m2 c2 ⟨-, s3⟩
  have p1 : Spells (r 7)
      (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.prevout)))) m2 := by
    refine spells_words s1 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c2.read (by region)).trans ?_
    all_goals x_fact
  have all2 : Changes (initWork r) m m2 := all1.trans (by region)
  have h2 := h.across all2
  have code' := codes .initData
  have outputs := h2.object.outputs
  x_run code' 515 523 539 632 839
  x_call leads_outputsHash host codes cover hasher (xs := tx.body.outputs.val)
    (count := h.fit.count) with q3 m3 c3 ⟨-, s5⟩
  have p1' : Spells (r 7)
      (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.prevout)))) m3 := by
    refine spells_words p1 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c3.read (by region)).trans ?_
    all_goals x_fact
  have p2 : Spells (r 7 + 32#64)
      (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.sequence)))) m3 := by
    refine spells_words s3 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c3.read (by region)).trans ?_
    all_goals x_fact
  have all3 : Changes (initWork r) m m3 := all2.trans (by region)
  have h3 := h.across all3
  have code' := codes .initData
  x_run code' 515 523 539 632 839
  refine .done ⟨rfl, rfl, ?_⟩
  dsimp only
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact all3.trans (by region)
  · refine spells_words p1' (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · refine spells_words p2 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · refine spells_words s5 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · x_fact
  · simp only [↓readPut, subLiteral]
  · simp only [↓readPut, subLiteral]
  · x_keeps

set_option maxRecDepth 65536 in
/-- The calls that hash the three hashes once more. -/
theorem leads_doubles (h : InitFrame p lib H fs r b tx coins outs m) (df : Forward u)
    (u4 : u 4 = r 4 - 120#64) (u12 : u 12 = r 7) (u13 : u 13 = r 4 - 104#64)
    (singles : Singles (r 7) tx.body m) :
    Leads p lib ⟨coreAMD64InitDataBase + 839#64, u, g, m, fs⟩
      (Reached (coreAMD64InitDataBase + 523#64) fs fun q out =>
        Changes [(r 4 - 4416#64, 4344), (r 7 + 161#64, 97)] m out ∧ Doubles (r 7) tx.body out ∧
          Forward q ∧ q 4 = r 4 - 120#64 ∧ q 13 = r 4 - 104#64 ∧ Keeps [3, 5, 12, 15] q u) := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have host := h.host
  have codes := h.codes
  have hasher := h.hasher
  have cover := h.cover
  have code' := codes .initData
  obtain ⟨s1, s2, s3⟩ := singles
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  x_run code' 515 523 539 632 839
  x_call leads_hashOfHash host codes cover hasher
    (text := by
      simp only [↓readPut]
      exact spells_across s1 (rs := [(r 4 - 128#64, 8)]) (by region) (length _) (by region))
    (length := length _) with q1 m1 c1 ⟨-, t1⟩
  have code' := codes .initData
  x_run code' 515 523 539 632 839
  x_call leads_hashOfHash host codes cover hasher
    (text := by
      simp only [↓readPut]
      exact spells_across s2 (rs := [(r 4 - 4416#64, 4344), (r 7 + 161#64, 32)]) (by region)
        (length _) (by region))
    (length := length _) with q2 m2 c2 ⟨-, t2⟩
  have d1 : Spells (r 7 + 161#64)
      (Sha256.sha256 (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.prevout))))) m2 := by
    refine spells_words t1 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c2.read (by region)).trans ?_
    all_goals x_fact
  have code' := codes .initData
  x_run code' 515 523 539 632 839
  x_call leads_hashOfHash host codes cover hasher
    (text := by
      simp only [↓readPut]
      exact spells_across s3 (rs := [(r 4 - 4416#64, 4344), (r 7 + 161#64, 64)]) (by region)
        (length _) (by region))
    (length := length _) with q3 m3 c3 ⟨-, t3⟩
  have d1' : Spells (r 7 + 161#64)
      (Sha256.sha256 (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.prevout))))) m3 := by
    refine spells_words d1 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c3.read (by region)).trans ?_
    all_goals x_fact
  have d2 : Spells (r 7 + 193#64)
      (Sha256.sha256 (Sha256.sha256 (encodeElems (tx.body.inputs.val.map (·.sequence))))) m3 := by
    refine spells_words t2 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c3.read (by region)).trans ?_
    all_goals x_fact
  have code' := codes .initData
  x_run code' 515 523 539 632 839
  refine .done ⟨rfl, rfl, ?_⟩
  dsimp only
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · region
  · x_fact
    rfl
  · refine spells_words d1' (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · refine spells_words d2 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · refine spells_words t3 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · x_fact
  · simp only [↓readPut, subLiteral]
  · simp only [↓readPut, subLiteral]
  · x_keeps

/-- The changes of the calls over the spent outputs are inside the part that
`Init` computes in. -/
theorem changes_spent (h : Changes [(r 4 - 4416#64, 4344), (r 7 + 96#64, 65)] m mem) :
    Changes (initWork r) m mem := by region

/-- So are those of the second hashes. -/
theorem changes_doubles (h : Changes [(r 4 - 4416#64, 4344), (r 7 + 161#64, 97)] m mem) :
    Changes (initWork r) m mem := by region

set_option maxRecDepth 65536 in
/-- The calls that hash the spent amounts and the spent scripts. -/
theorem leads_spent (h : InitFrame p lib H fs r b tx coins outs m) (df : Forward u)
    (u4 : u 4 = r 4 - 120#64) (u12 : u 12 = r 7) (u13 : u 13 = r 4 - 104#64) :
    Leads p lib ⟨coreAMD64InitDataBase + 632#64, u, g, m, fs⟩
      (Reached (coreAMD64InitDataBase + 539#64) fs fun q out =>
        Changes [(r 4 - 4416#64, 4344), (r 7 + 96#64, 65)] m out ∧ Spent (r 7) coins out ∧
          Forward q ∧ q 4 = r 4 - 120#64 ∧ Keeps [5, 12, 15] q u) := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have host := h.host
  have codes := h.codes
  have hasher := h.hasher
  have cover := h.cover
  have code' := codes .initData
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  have vsize : (coins.map fun c : Coin => c.output.value).length = coins.length :=
    List.length_map _
  have records := h.records
  have few : coins.length < 2 ^ 31 := by
    have := h.fit.many
    have := h.count
    have : largeLimit = 268435456 := rfl
    omega
  have header : Owned (reads p) (writes p) 8 (r 7 + 264#64, 16) := by region
  have first : readLE m (r 7 + 264#64) 8 = b := h.first
  have last : readLE m (r 7 + 264#64 + 8#64) 8 =
      b + BitVec.ofNat 64 (40 * (coins.map fun c : Coin => c.output.value).length) := by
    rw [vsize, BitVec.add_assoc]
    exact h.last
  have table : Owned (reads p) (writes p) 8
      (b, 40 * (coins.map fun c : Coin => c.output.value).length) := by
    rw [vsize, ← records]
    exact h.outputs.own
  have values : ∀ j, ∀ lt : j < (coins.map fun c : Coin => c.output.value).length,
      readLE m (b + BitVec.ofNat 64 (40 * j)) 8 =
        (coins.map fun c : Coin => c.output.value)[j].toBitVec := by
    intro j lt
    rw [List.getElem_map]
    exact h.amounts j (vsize ▸ lt)
  have small : (coins.map fun c : Coin => c.output.value).length < 2 ^ 31 := by
    rw [vsize]
    exact few
  have offRecords : Apart (r 4 - 128#64 - 4280#64, 4288)
      (b, 40 * (coins.map fun c : Coin => c.output.value).length) := by
    rw [vsize, ← records]
    exact (h.apart.2.1 _ (.head _)).mono (by region)
  have offOutputs : ∀ g ∈ outputRanges b outs, Apart (r 4 - 128#64 - 4264#64, 4272) g :=
    fun g mem => (h.apart.2.1 g mem).mono (by region)
  x_run code' 539 632
  x_call leads_spentAmountsHash host codes cover hasher
    (vs := coins.map fun c : Coin => c.output.value) (b := b)
    (values := by
      intro j lt
      refine Eq.trans ?_ (values j lt)
      exact (show Changes [(r 4 - 128#64, 8)] m _ by region).read (by region))
    (count := small)
    with q1 m1 c1 ⟨-, t1⟩
  have code' := codes .initData
  have size2 : outs.length = (coins.map fun c : Coin => c.output.scriptPubKey).length := by
    rw [List.length_map]
    exact records
  have same : outs.map Prod.fst = (coins.map fun c : Coin => c.output.scriptPubKey).map
      (·.code.val) := by
    rw [List.map_map]
    exact h.scripts
  have all1 : Changes [(r 4 - 4416#64, 4344), (r 7 + 96#64, 65)] m m1 := by region
  have h1 := h.across (changes_spent all1)
  have outputs := h1.outputs
  have first1 : readLE m1 (r 7 + 264#64) 8 = b := h1.first
  have last1 : readLE m1 (r 7 + 264#64 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) := by
    rw [records, BitVec.add_assoc]
    exact h1.last
  have header1 : Owned (reads p) (writes p) 8 (r 7 + 264#64, 16) := by region
  x_run code' 539 632
  x_call leads_spentScriptsHash host codes cover hasher
    (scripts := coins.map fun c : Coin => c.output.scriptPubKey) (b := b) (same := same)
    (last := by
      x_side
      rw [vsize, records])
    (outputs := by exact (h.across (changes_spent (by region))).outputs)
    (off := by
      intro g mem
      simp only [↓readPut, readKnown, subLiteral]
      exact (h.apart.2.1 g mem).mono (by region))
    with q2 m2 c2 ⟨-, t2⟩
  have d1 : Spells (r 7 + 96#64) (shaAmounts (coins.map (·.output))) m2 := by
    rw [shaAmounts, List.map_map]
    refine spells_words t1 (length _) ?_ ?_ ?_ ?_
    all_goals refine (c2.read (by region)).trans ?_
    all_goals x_fact
  have code' := codes .initData
  x_run code' 539 632
  refine .done ⟨rfl, rfl, ?_⟩
  dsimp only
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · region
  · x_fact
    rfl
  · refine spells_words d1 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · rw [shaScriptPubKeys, List.map_map]
    refine spells_words t2 (length _) ?_ ?_ ?_ ?_
    all_goals x_fact
  · x_fact
  · simp only [↓readPut, subLiteral]
  · x_keeps

end BtcLean.Impl.ISA.X86.Chain
