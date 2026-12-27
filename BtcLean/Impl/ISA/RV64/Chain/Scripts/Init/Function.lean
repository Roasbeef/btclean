import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Compute
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Entry
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Scan

/-!
  # `PrecomputedTransactionData::Init` of Core on RV64

  Core computes the hashes of a transaction once, before it checks the scripts
  of the inputs. The function looks at the witnesses and the spent scripts,
  and hashes what the signature versions that occur need.

  Checked claims: none yet.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Serialize (Codec encodeElems)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic
open BtcLean.Impl.ISA.BlockImages hiding coreRV64InitDataBase
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot
open ShaReply (argument)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell b : Word}
  {m₀ m mem₁ mem : Memory} {r u : Nat → Word} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

private theorem argument_spells {d : Word} {bytes : List UInt8} (h : Spells d bytes m)
    (length : bytes.length = 32) : argument m d 32#64 = bytes :=
  ShaReply.reads (by rw [length]) (by omega) h

private theorem segwit_hashes {d : Word} {body : TxBody} (h : Doubles d body m) :
    SegwitHashes d body m := by
  obtain ⟨ready, one, two, three⟩ := h
  have length : ∀ x : List UInt8, (Sha256.sha256d x).length = 32 := Sha256.sha256d_length
  refine ⟨ready, ?_, ?_, argument_spells three (length _)⟩
  · rw [inputCommitments, List.map_map]
    exact argument_spells one (length _)
  · rw [inputCommitments, List.map_map]
    exact argument_spells two (length _)

private theorem taproot_hashes {d : Word} {body : TxBody} (singles : Singles d body m)
    (spent : Spent d coins m) : TaprootHashes d body (coins.map (·.output)) m := by
  obtain ⟨one, two, three⟩ := singles
  obtain ⟨ready, four, five⟩ := spent
  have length : ∀ x : List UInt8, (Sha256.sha256 x).length = 32 := Sha256.sha256_length
  refine ⟨ready, ?_, ?_, ?_, argument_spells four (length _), argument_spells five (length _)⟩
  · rw [shaPrevouts, inputCommitments, List.map_map]
    exact argument_spells one (length _)
  · rw [shaSequences, inputCommitments, List.map_map]
    exact argument_spells two (length _)
  · exact argument_spells three (length _)

/-- The end of the function, from the memory that the calls have written. -/
private theorem leads_done (site : InitSite p lib H r cell tx coins b outs m)
    (frame : InitFrame p lib H r cell b tx coins outs mem₁)
    (saved : SavedAt r (readLE m cell 8) mem₁)
    (entry : Changes [(r 2 - 128#64, 128), (r 10 + 264#64, 25), (r 12, 24)] m mem₁)
    (zeros : Zeros mem₁ (r 12) 24)
    (third : readLE mem₁ (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length))
    (work : Changes (initWork r) mem₁ mem) (u2 : u 2 = r 2 - 128#64) (u20 : u 20 = cell)
    (others : Keeps [3, 4, 25, 26, 27] u r)
    (segwit : UsesSegwit tx coins → SegwitHashes (r 10) tx.body mem)
    (taproot : UsesTaproot tx coins → TaprootHashes (r 10) tx.body (coins.map (·.output)) mem) :
    Leads p lib ⟨coreRV64InitDataBase + 378#64, u, mem⟩
      (Handed H ⟨coreRV64InitDataBase, r, m⟩ (initRanges r) fun _ heap =>
        Changes (initRanges r) m heap ∧ readLE heap (r 10 + 264#64) 8 = b ∧
          readLE heap (r 10 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE heap (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE heap (r 10 + 288#64) 1 = 1#64 ∧ Zeros heap (r 12) 24 ∧
          (UsesSegwit tx coins → SegwitHashes (r 10) tx.body heap) ∧
          (UsesTaproot tx coins →
            TaprootHashes (r 10) tx.body (coins.map (·.output)) heap)) := by
  have stack := site.stack
  have data := site.data
  have header := site.header
  have after := frame.across work
  have total : Changes (initRanges r) m mem :=
    (show Changes (initRanges r) m mem₁ by region).trans (by region)
  have frozen : Frozen p m mem := by
    refine Frozen.changes total fun g member => ?_
    simp only [initRanges, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact stack.write
    · exact data.write
    · exact header.write
  have same : readLE mem cell 8 = readLE m cell 8 :=
    (Given.mk site.host.guard site.host.guardFixed).first frozen 8 (by omega)
  have saved' : SavedAt r (readLE mem cell 8) mem := by
    obtain ⟨canary, s8, s7, s6, s5, s4, s3, s2, s1, s0, ra⟩ := saved
    have sd : Apart (r 2 - 65536#64, 65536) (r 10, 296) := frame.apart.1
    refine ⟨(work.read (by region)).trans (canary.trans same.symm), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    all_goals refine (work.read (by region)).trans ?_
    all_goals assumption
  have sd : Apart (r 2 - 65536#64, 65536) (r 10, 296) := frame.apart.1
  have room : readLE mem (r 10 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) :=
    (work.read (by region)).trans third
  obtain ⟨stackRest, rest⟩ := List.pairwise_cons.mp site.gaps
  obtain ⟨dataRest, _⟩ := List.pairwise_cons.mp rest
  have sh : Apart (r 2 - 65536#64, 65536) (r 12, 24) := stackRest _ (.tail _ (.head _))
  have dh : Apart (r 10, 296) (r 12, 24) := dataRest _ (.head _)
  have cleared : Zeros mem (r 12) 24 := fun i lt =>
    (work.byte (a := r 12) (n := 24) (by region) lt).trans (zeros i lt)
  have own : ∀ g ∈ initRanges r, H.Owned m g.1 g.2 := by
    intro g member
    simp only [initRanges, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact site.stackTaken
    · exact site.dataTaken
    · exact site.headerTaken
  refine (leads_exit after.host after.codes site.link stack saved' u2 u20 others).mono
    fun t h => ?_
  obtain ⟨pc, top, kept, rfl⟩ := h
  exact ⟨⟨pc, top, kept⟩, Heap.Keeps.changes total own, total, after.first, after.last, room,
    after.ready, cleared, segwit, taproot⟩

end BtcLean.Impl.ISA.RV64.Chain
