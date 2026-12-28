import BtcLean.Impl.ISA.BlockImages.CoreInitRV64
import BtcLean.Impl.ISA.RV64.Chain.ByteLibrary
import BtcLean.Impl.ISA.RV64.Chain.Objects.TxAt
import BtcLean.Impl.ISA.RV64.Chain.Reached
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Frame
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.HashOfHash
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Inputs
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Outputs
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentAmounts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.SpentScripts
import BtcLean.Impl.ISA.RV64.Chain.Scripts.PreparesData
import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # The hash calls of `Init`

  After the loop over the inputs, `Init` calls the five hash functions in the
  order that the signature versions need, and copies each hash into the data
  object. Every lemma starts in the memory of an `InitFrame` and states which
  bytes its calls change, so the hashes of the earlier calls survive the later
  ones.

  Checked claims:
  * `leads_allSingles` and `leads_plainSingles`: the three single SHA-256 hashes
    over the inputs and outputs, on the two ways into them.
  * `leads_doubles`: the double hashes of BIP143 and their flag.
  * `leads_spent`: the hashes of BIP341 over the spent amounts and scripts, and
    their flag.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize (Codec encodeElems)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.BlockImages hiding coreRV64InitDataBase
open BtcLean.Script.Sighash.Taproot
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell b : Word}
  {m mem : Memory} {r u : Nat → Word} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

/-- The three single SHA-256 hashes over the transaction are at the start of the
data object. -/
abbrev Singles (d : Word) (body : TxBody) (m : Memory) : Prop :=
  Spells d (Sha256.sha256 (encodeElems (body.inputs.val.map (·.prevout)))) m ∧
    Spells (d + 32#64) (Sha256.sha256 (encodeElems (body.inputs.val.map (·.sequence)))) m ∧
      Spells (d + 64#64) (Sha256.sha256 (encodeElems body.outputs.val)) m

private theorem spells_moved {c d : Word} {bytes : List UInt8} {old new : Memory}
    (h : Spells d bytes old) (copy : Copy old new c d 32) (length : bytes.length = 32) :
    Spells c bytes new := fun i lt => (copy i (length ▸ lt)).trans (h i lt)

private theorem changes_flag (m : Memory) (a : Word) :
    Changes [(a, 1)] m (storeLE 1 m a 1#64) := fun x gap => by
  have far : 1 ≤ (x - a).toNat := gap (a, 1) (List.mem_singleton_self _)
  simp only [storeLE]
  rw [ite_eq_right (by omega)]

private theorem read_flag (m : Memory) (a : Word) : readLE (storeLE 1 m a 1#64) a 1 = 1#64 := by
  simp [readLE, storeLE]

/-- The later hashes are inside the part that `Init` computes in. -/
theorem work_doubles
    (h : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m mem) :
    Changes (initWork r) m mem := by region

/-- So are the hashes over the spent outputs. -/
theorem work_spent
    (h : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m mem) :
    Changes (initWork r) m mem := by region

/-- The three calls that hash the inputs and outputs of a transaction with a
taproot spend. -/
theorem leads_allSingles (h : InitFrame p lib H r cell b tx coins outs m)
    (u2 : u 2 = r 2 - 128#64) (u9 : u 9 = r 10) (u19 : u 19 = r 11) :
    Leads p lib ⟨coreRV64InitDataBase + 462#64, u, m⟩
      (Reached (coreRV64InitDataBase + 544#64) fun w out =>
        Changes (initWork r) m out ∧ Singles (r 10) tx.body out ∧
          Keeps [2, 3, 4, 9, 19, 20, 21, 25, 26, 27] w u ∧
          w 8 = r 2 - 128#64 ∧ w 18 = r 10 + 64#64 ∧ w 22 = r 10 + 32#64) := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have code' := h.codes .initData
  have inputs := h.object.inputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_prevoutsHash h.host h.codes h.cover h.hasher (xs := tx.body.inputs.val)
    with q1 m1 c1 ⟨-, s1⟩
  have all1 : Changes (initWork r) m m1 := by region
  have h1 := h.across all1
  have code' := h1.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h1.host.bytes (n := 32) (al := 16) (be := 8) with q2 m2 c2 ⟨-, copy2⟩
  have all2 : Changes (initWork r) m m2 := all1.trans (by region)
  have h2 := h.across all2
  have code' := h2.codes .initData
  have inputs := h2.object.inputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_sequencesHash h2.host h2.codes h2.cover h2.hasher (xs := tx.body.inputs.val)
    with q3 m3 c3 ⟨-, s3⟩
  have all3 : Changes (initWork r) m m3 := all2.trans (by region)
  have h3 := h.across all3
  have code' := h3.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h3.host.bytes (n := 32) (al := 16) (be := 8) with q4 m4 c4 ⟨-, copy4⟩
  have all4 : Changes (initWork r) m m4 := all3.trans (by region)
  have h4 := h.across all4
  have code' := h4.codes .initData
  have outputs := h4.object.outputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_outputsHash h4.host h4.codes h4.cover h4.hasher (xs := tx.body.outputs.val)
    (count := h4.fit.count) with q5 m5 c5 ⟨-, s5⟩
  have all5 : Changes (initWork r) m m5 := all4.trans (by region)
  have h5 := h.across all5
  have code' := h5.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h5.host.bytes (n := 32) (al := 16) (be := 8) with q6 m6 c6 ⟨-, copy6⟩
  have all6 : Changes (initWork r) m m6 := all5.trans (by region)
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  refine reached ⟨all6, ⟨?_, ?_, ?_⟩, by rv_keeps, by rv_fact, by rv_fact, by rv_fact⟩
  · refine spells_across (spells_across (spells_across (spells_across
      (spells_moved s1 copy2 (length _)) c3 (length _) (by region)) c4 (length _) (by region))
      c5 (length _) (by region)) c6 (length _) (by region)
  · exact spells_across (spells_across (spells_moved s3 copy4 (length _)) c5 (length _)
      (by region)) c6 (length _) (by region)
  · exact spells_moved s5 copy6 (length _)

/-- The same calls for a transaction without a taproot spend. The vector is
ready, so the function goes on to the hashes over the spent outputs. -/
theorem leads_plainSingles (h : InitFrame p lib H r cell b tx coins outs m)
    (u2 : u 2 = r 2 - 128#64) (u9 : u 9 = r 10) (u19 : u 19 = r 11) :
    Leads p lib ⟨coreRV64InitDataBase + 292#64, u, m⟩ fun t =>
      t.pc = coreRV64InitDataBase + 640#64 ∧ Changes (initWork r) m t.mem ∧
        Singles (r 10) tx.body t.mem ∧ Keeps [2, 3, 4, 9, 20, 25, 26, 27] t.regs u ∧
          t.regs 8 = r 2 - 128#64 := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have code' := h.codes .initData
  have inputs := h.object.inputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_prevoutsHash h.host h.codes h.cover h.hasher (xs := tx.body.inputs.val)
    with q1 m1 c1 ⟨-, s1⟩
  have all1 : Changes (initWork r) m m1 := by region
  have h1 := h.across all1
  have code' := h1.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h1.host.bytes (n := 32) (al := 16) (be := 8) with q2 m2 c2 ⟨-, copy2⟩
  have all2 : Changes (initWork r) m m2 := all1.trans (by region)
  have h2 := h.across all2
  have code' := h2.codes .initData
  have inputs := h2.object.inputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_sequencesHash h2.host h2.codes h2.cover h2.hasher (xs := tx.body.inputs.val)
    with q3 m3 c3 ⟨-, s3⟩
  have all3 : Changes (initWork r) m m3 := all2.trans (by region)
  have h3 := h.across all3
  have code' := h3.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h3.host.bytes (n := 32) (al := 16) (be := 8) with q4 m4 c4 ⟨-, copy4⟩
  have all4 : Changes (initWork r) m m4 := all3.trans (by region)
  have h4 := h.across all4
  have code' := h4.codes .initData
  have outputs := h4.object.outputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_outputsHash h4.host h4.codes h4.cover h4.hasher (xs := tx.body.outputs.val)
    (count := h4.fit.count) with q5 m5 c5 ⟨-, s5⟩
  have all5 : Changes (initWork r) m m5 := all4.trans (by region)
  have h5 := h.across all5
  have code' := h5.codes .initData
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h5.host.bytes (n := 32) (al := 16) (be := 8) with q6 m6 c6 ⟨-, copy6⟩
  have all6 : Changes (initWork r) m m6 := all5.trans (by region)
  have code' := (h.across all6).codes .initData
  have ready := h.ready
  rv_run code' 370 378 462 544 628 640
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  refine .done ?_
  dsimp only
  refine ⟨rfl, all6, ⟨?_, ?_, ?_⟩, by rv_keeps, by rv_fact⟩
  · refine spells_across (spells_across (spells_across (spells_across
      (spells_moved s1 copy2 (length _)) c3 (length _) (by region)) c4 (length _) (by region))
      c5 (length _) (by region)) c6 (length _) (by region)
  · exact spells_across (spells_across (spells_moved s3 copy4 (length _)) c5 (length _)
      (by region)) c6 (length _) (by region)
  · exact spells_moved s5 copy6 (length _)

/-- The three double SHA-256 hashes of BIP143 are in the data object. -/
abbrev Doubles (d : Word) (body : TxBody) (m : Memory) : Prop :=
  readLE m (d + 257#64) 1 = 1#64 ∧
    Spells (d + 161#64) (Sha256.sha256d (encodeElems (body.inputs.val.map (·.prevout)))) m ∧
      Spells (d + 193#64) (Sha256.sha256d (encodeElems (body.inputs.val.map (·.sequence)))) m ∧
        Spells (d + 225#64) (Sha256.sha256d (encodeElems body.outputs.val)) m

/-- The calls that hash the three hashes once more. -/
theorem leads_doubles (h : InitFrame p lib H r cell b tx coins outs m)
    (u2 : u 2 = r 2 - 128#64) (u8 : u 8 = r 2 - 128#64) (u9 : u 9 = r 10)
    (u18 : u 18 = r 10 + 64#64) (u22 : u 22 = r 10 + 32#64) (singles : Singles (r 10) tx.body m) :
    Leads p lib ⟨coreRV64InitDataBase + 544#64, u, m⟩ fun t =>
      (u 21 = 0#64 ∧ t.pc = coreRV64InitDataBase + 378#64 ∨
          u 21 ≠ 0#64 ∧ t.pc = coreRV64InitDataBase + 640#64) ∧
        Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m t.mem ∧
          Doubles (r 10) tx.body t.mem ∧
          Keeps [2, 3, 4, 8, 9, 20, 25, 26, 27] t.regs u := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have code' := h.codes .initData
  obtain ⟨s1, s2, s3⟩ := singles
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  rv_run code' 370 378 462 544 628 640
  rv_call leads_hashOfHash h.host h.codes h.cover h.hasher (text := s1) (length := length _)
    with q1 m1 c1 t1
  have all1 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m1 := by region
  have h1 := h.across (work_doubles all1)
  have code' := h1.codes .initData
  have s2 := spells_across s2 c1 (length _) (by region)
  have s3 := spells_across s3 c1 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h1.host.bytes (n := 32) (al := 16) (be := 1) with q2 m2 c2 ⟨-, copy2⟩
  have all2 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m2 := all1.trans (by region)
  have h2 := h.across (work_doubles all2)
  have code' := h2.codes .initData
  have d1 := spells_moved t1 copy2 (length _)
  have s2 := spells_across s2 c2 (length _) (by region)
  have s3 := spells_across s3 c2 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_hashOfHash h2.host h2.codes h2.cover h2.hasher (text := s2) (length := length _)
    with q3 m3 c3 t3
  have all3 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m3 := all2.trans (by region)
  have h3 := h.across (work_doubles all3)
  have code' := h3.codes .initData
  have d1 := spells_across d1 c3 (length _) (by region)
  have s3 := spells_across s3 c3 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h3.host.bytes (n := 32) (al := 16) (be := 1) with q4 m4 c4 ⟨-, copy4⟩
  have all4 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m4 := all3.trans (by region)
  have h4 := h.across (work_doubles all4)
  have code' := h4.codes .initData
  have d2 := spells_moved t3 copy4 (length _)
  have d1 := spells_across d1 c4 (length _) (by region)
  have s3 := spells_across s3 c4 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_hashOfHash h4.host h4.codes h4.cover h4.hasher (text := s3) (length := length _)
    with q5 m5 c5 t5
  have all5 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m5 := all4.trans (by region)
  have h5 := h.across (work_doubles all5)
  have code' := h5.codes .initData
  have d1 := spells_across d1 c5 (length _) (by region)
  have d2 := spells_across d2 c5 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h5.host.bytes (n := 32) (al := 16) (be := 1) with q6 m6 c6 ⟨-, copy6⟩
  have d3 := spells_moved t5 copy6 (length _)
  have d1 := spells_across d1 c6 (length _) (by region)
  have d2 := spells_across d2 c6 (length _) (by region)
  have all6 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m m6 := all5.trans (by region)
  have h6 := h.across (work_doubles all6)
  have code' := h6.codes .initData
  rv_run code' 370 378 462 544 628 640
  have mark := changes_flag m6 (r 10 + 257#64)
  have all7 : Changes [(r 2 - 4416#64, 4320), (r 10 + 161#64, 97)] m
      (storeLE 1 m6 (r 10 + 257#64) 1#64) := all6.trans (by region)
  have h7 := h.across (work_doubles all7)
  have d1 := spells_across d1 mark (length _) (by region)
  have d2 := spells_across d2 mark (length _) (by region)
  have d3 := spells_across d3 mark (length _) (by region)
  have d0 := read_flag m6 (r 10 + 257#64)
  generalize storeLE 1 m6 (r 10 + 257#64) 1#64 = m7 at all7 h7 d0 d1 d2 d3 ⊢
  have code' := h7.codes .initData
  have ready := h.ready
  rv_run code' 370 378 462 544 628 640
  refine leads_branch (fun yes => ?_) fun no => ?_
  · refine .done ?_
    dsimp only
    exact ⟨.inl ⟨yes, rfl⟩, all7, ⟨d0, d1, d2, d3⟩, by rv_keeps⟩
  · rv_run code' 370 378 462 544 628 640
    refine .done ?_
    dsimp only
    exact ⟨.inr ⟨no, rfl⟩, all7, ⟨d0, d1, d2, d3⟩, by rv_keeps⟩

/-- The two hashes over the spent outputs are in the data object. -/
abbrev Spent (d : Word) (coins : List Coin) (m : Memory) : Prop :=
  readLE m (d + 160#64) 1 = 1#64 ∧
    Spells (d + 96#64) (shaAmounts (coins.map (·.output))) m ∧
      Spells (d + 128#64) (shaScriptPubKeys (coins.map (·.output))) m

/-- The calls that hash the spent amounts and the spent scripts. -/
theorem leads_spent (h : InitFrame p lib H r cell b tx coins outs m)
    (u2 : u 2 = r 2 - 128#64) (u8 : u 8 = r 2 - 128#64) (u9 : u 9 = r 10) :
    Leads p lib ⟨coreRV64InitDataBase + 640#64, u, m⟩ fun t =>
      t.pc = coreRV64InitDataBase + 378#64 ∧
        Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m t.mem ∧
        Spent (r 10) coins t.mem ∧ Keeps [2, 3, 4, 20, 25, 26, 27] t.regs u := by
  have keep := h.host.keep
  have stack := h.stack
  have data := h.data
  have sd := h.apart.1
  have code' := h.codes .initData
  have vsize : (coins.map fun c : Coin => c.output.value).length = coins.length := List.length_map _
  have records := h.records
  have few : coins.length < 2 ^ 31 := by
    have := h.fit.many
    have := h.count
    have : largeLimit = 268435456 := rfl
    omega
  have header : Owned p.readable p.writable 8 (r 10 + 264#64, 16) := by region
  have first : readLE m (r 10 + 264#64) 8 = b := h.first
  have last : readLE m (r 10 + 264#64 + 8#64) 8 =
      b + BitVec.ofNat 64 (40 * (coins.map fun c : Coin => c.output.value).length) := by
    rw [vsize, BitVec.add_assoc]
    exact h.last
  have table : Owned p.readable p.writable 8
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
  have offRecords : Apart (r 2 - 128#64 - 4288#64, 4288)
      (b, 40 * (coins.map fun c : Coin => c.output.value).length) := by
    rw [vsize, ← records]
    exact (h.apart.2.1 _ (.head _)).mono (by region)
  have offOutputs : ∀ g ∈ outputRanges b outs, Apart (r 2 - 128#64 - 4272#64, 4272) g :=
    fun g mem => (h.apart.2.1 g mem).mono (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_spentAmountsHash h.host h.codes h.cover h.hasher
    (vs := coins.map fun c : Coin => c.output.value) (b := b)
    (values := values) (count := small)
    with q1 m1 c1 ⟨-, t1⟩
  have all1 : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m m1 := by region
  have h1 := h.across (work_spent all1)
  have code' := h1.codes .initData
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h1.host.bytes (n := 32) (al := 16) (be := 8) with q2 m2 c2 ⟨-, copy2⟩
  have all2 : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m m2 := all1.trans (by region)
  have h2 := h.across (work_spent all2)
  have code' := h2.codes .initData
  have d1 := spells_moved t1 copy2 (length _)
  have size2 : outs.length = (coins.map fun c : Coin => c.output.scriptPubKey).length := by
    rw [List.length_map]
    exact records
  have same : outs.map Prod.fst = (coins.map fun c : Coin => c.output.scriptPubKey).map
      (·.code.val) := by
    rw [List.map_map]
    exact h.scripts
  have header : Owned p.readable p.writable 8 (r 10 + 264#64, 16) := by region
  have first : readLE m2 (r 10 + 264#64) 8 = b := h2.first
  have last : readLE m2 (r 10 + 264#64 + 8#64) 8 = b + BitVec.ofNat 64 (40 * outs.length) := by
    rw [records, BitVec.add_assoc]
    exact h2.last
  have outputs := h2.outputs
  rv_run code' 370 378 462 544 628 640
  rv_call leads_spentScriptsHash h2.host h2.codes h2.cover h2.hasher
    (scripts := coins.map fun c : Coin => c.output.scriptPubKey) (b := b) (same := same)
    with q3 m3 c3 ⟨-, t3⟩
  have all3 : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m m3 := all2.trans (by region)
  have h3 := h.across (work_spent all3)
  have code' := h3.codes .initData
  have d1 := spells_across d1 c3 (length _) (by region)
  rv_run code' 370 378 462 544 628 640
  rv_call leads_copy h3.host.bytes (n := 32) (al := 16) (be := 8) with q4 m4 c4 ⟨-, copy4⟩
  have all4 : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m m4 := all3.trans (by region)
  have h4 := h.across (work_spent all4)
  have code' := h4.codes .initData
  have d1 := spells_across d1 c4 (length _) (by region)
  have d2 := spells_moved t3 copy4 (length _)
  rv_run code' 370 378 462 544 628 640
  have mark := changes_flag m4 (r 10 + 160#64)
  have all5 : Changes [(r 2 - 4416#64, 4320), (r 10 + 96#64, 65)] m
      (storeLE 1 m4 (r 10 + 160#64) 1#64) :=
    all4.trans (by region)
  have d1 := spells_across d1 mark (length _) (by region)
  have d2 := spells_across d2 mark (length _) (by region)
  have d0 := read_flag m4 (r 10 + 160#64)
  generalize storeLE 1 m4 (r 10 + 160#64) 1#64 = m5 at all5 d0 d1 d2 ⊢
  refine .done ?_
  dsimp only
  refine ⟨rfl, all5, ⟨d0, ?_, ?_⟩, by rv_keeps⟩
  · rw [shaAmounts, List.map_map]
    exact d1
  · rw [shaScriptPubKeys, List.map_map]
    exact d2

end BtcLean.Impl.ISA.RV64.Chain
