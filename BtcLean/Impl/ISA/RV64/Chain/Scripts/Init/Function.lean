import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Compute
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Entry
import BtcLean.Impl.ISA.RV64.Chain.Scripts.Init.Scan

/-!
  # `PrecomputedTransactionData::Init` of Core on RV64

  Core computes the hashes of a transaction once, before it checks the scripts
  of the inputs. The function looks at the witnesses and the spent scripts,
  and hashes what the signature versions that occur need.

  Checked claims:
  * `preparesData`: the machine code returns with the spent outputs in the data
    object, and with the hashes of BIP143 and of BIP341 whenever an input needs
    them.

  Limits: the theorem is about the call with `force` false. It assumes that the
  code of `Init` and of the hasher is linked, that the library serves SHA-256,
  and that the constants of the divisions are in memory.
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
    (saved : InitSaved r (readLE m cell 8) mem₁)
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
  have saved' : InitSaved r (readLE mem cell 8) mem := by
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

/-- `Init` moves the spent outputs into the data object and computes the hashes
that the signature versions of the transaction need. The code of the function
and of the hasher is linked, and the library serves SHA-256. -/
theorem preparesData (codes : Linked p CoreInitRV64.image m₀) (hasher : Linked p hasherImage m₀)
    (cover : lib.Covers (CoreSha.library p)) (inverses : Inverses p m₀) :
    PreparesData lib H m₀ := by
  intro r cell tx coins b outs m kept site
  refine (leads_entry site (codes.frozen kept) (hasher.frozen kept) cover
    (inverses.frozen kept)).bind fun t entry => ?_
  obtain ⟨tpc, u, mem₁⟩ := t
  dsimp only at entry ⊢
  obtain ⟨rfl, changes, zeros, frame, room, saved, t2, t9, t10, t12, t14, t15, t16, t17, t18, t19,
    t20, t21, others⟩ := entry
  have few : coins.length < 2 ^ 31 := by
    have := site.fit.many
    have := site.count
    have : largeLimit = 268435456 := rfl
    omega
  have some : 0 < coins.length := site.count ▸ site.fit.some
  have witness : ∀ i < coins.length,
      StackAt p (readLE mem₁ (r 11) 8 + 80#64 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i)
        mem₁ := by
    intro i lt
    have length : (witnessStacks tx).length = coins.length := by
      rw [witnessStacks, List.length_map, List.length_range, site.count]
    have row := frame.object.witness.at (i := i) (by omega)
    simpa only [witnessStacks, List.getElem_map, List.getElem_range] using row
  have start : readLE mem₁ (r 11) 8 = readLE m (r 11) 8 := by
    have data := site.data
    have stack := site.stack
    have header := site.header
    have frozen : Frozen p m mem₁ := by
      refine Frozen.changes changes fun g member => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Owned.write (by region : Owned p.readable p.writable 16 (r 2 - 128#64, 128))
      · exact Owned.write (by region : Owned p.readable p.writable 8 (r 10 + 264#64, 25))
      · exact header.write
    exact site.object.object.first frozen 8 (by omega)
  refine (leads_inputScan frame.codes frame.outputs frame.scripts witness
    (by rw [t9]; exact frame.data) (by rw [t9]; exact frame.ready) some few t10 t12 t14
    (by rw [t15, start]) t16 t17 t18 t21).bind fun s scan => ?_
  obtain ⟨spc, v, mem₂⟩ := s
  obtain ⟨same, kept', exit⟩ := scan
  dsimp only at same kept' exit ⊢
  subst mem₂
  have v2 : v 2 = r 2 - 128#64 := (kept' 2 (by decide)).trans t2
  have v9 : v 9 = r 10 := (kept' 9 (by decide)).trans t9
  have v19 : v 19 = r 11 := (kept' 19 (by decide)).trans t19
  have v20 : v 20 = cell := (kept' 20 (by decide)).trans t20
  have rest : Keeps [3, 4, 25, 26, 27] v r := fun j mem =>
    (kept' j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 9, 19, 20, 25, 26, 27] by decide) mem)).trans
      (others j mem)
  rcases exit with ⟨rfl, tap⟩ | ⟨rfl, noSegwit, -⟩ | ⟨rfl, noSegwit, noTaproot⟩
  · refine (leads_allSingles frame v2 v9 v19).bind fun a h => ?_
    obtain ⟨apc, w, mem₃⟩ := a
    obtain ⟨rfl, work1, singles, keeps1, w8, w18, w22⟩ := h
    dsimp only at work1 singles keeps1 w8 w18 w22 ⊢
    have w2 : w 2 = r 2 - 128#64 := (keeps1 2 (by decide)).trans v2
    have w9 : w 9 = r 10 := (keeps1 9 (by decide)).trans v9
    have w20 : w 20 = cell := (keeps1 20 (by decide)).trans v20
    have rest1 : Keeps [3, 4, 25, 26, 27] w r := fun j mem =>
      (keeps1 j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 9, 19, 20, 21, 25, 26, 27] by decide)
        mem)).trans (rest j mem)
    have frame1 := frame.across work1
    refine (leads_doubles frame1 w2 w8 w9 w18 w22 singles).bind fun d h => ?_
    obtain ⟨dpc, x, mem₄⟩ := d
    obtain ⟨branch, work2, doubles, keeps2⟩ := h
    dsimp only at branch work2 doubles keeps2 ⊢
    have x2 : x 2 = r 2 - 128#64 := (keeps2 2 (by decide)).trans w2
    have x8 : x 8 = r 2 - 128#64 := (keeps2 8 (by decide)).trans w8
    have x9 : x 9 = r 10 := (keeps2 9 (by decide)).trans w9
    have x20 : x 20 = cell := (keeps2 20 (by decide)).trans w20
    have rest2 : Keeps [3, 4, 25, 26, 27] x r := fun j mem =>
      (keeps2 j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 8, 9, 20, 25, 26, 27] by decide)
        mem)).trans (rest1 j mem)
    have both : Changes (initWork r) mem₁ mem₄ := work1.trans (work_doubles work2)
    have sd := frame.apart.1
    have stack := frame.stack
    have data := frame.data
    have length : ∀ y : List UInt8, (Sha256.sha256 y).length = 32 := Sha256.sha256_length
    have singles' : Singles (r 10) tx.body mem₄ :=
      ⟨spells_across singles.1 work2 (length _) (by region),
        spells_across singles.2.1 work2 (length _) (by region),
        spells_across singles.2.2 work2 (length _) (by region)⟩
    rcases branch with ⟨flag, rfl⟩ | ⟨-, rfl⟩
    · have noTaproot : ¬UsesTaproot tx coins := fun uses =>
        tap uses ((keeps1 21 (by decide)).symm.trans flag)
      exact leads_done site frame saved changes zeros room both x2 x20 rest2
        (fun _ => segwit_hashes doubles) (fun uses => absurd uses noTaproot)
    · have frame2 := frame.across both
      refine (leads_spent frame2 x2 x8 x9).bind fun e h => ?_
      obtain ⟨epc, y, mem₅⟩ := e
      obtain ⟨rfl, work3, spent, keeps3⟩ := h
      dsimp only at work3 spent keeps3 ⊢
      have y2 : y 2 = r 2 - 128#64 := (keeps3 2 (by decide)).trans x2
      have y20 : y 20 = cell := (keeps3 20 (by decide)).trans x20
      have rest3 : Keeps [3, 4, 25, 26, 27] y r := fun j mem =>
        (keeps3 j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 20, 25, 26, 27] by decide)
          mem)).trans (rest2 j mem)
      have singles'' : Singles (r 10) tx.body mem₅ :=
        ⟨spells_across singles'.1 work3 (length _) (by region),
          spells_across singles'.2.1 work3 (length _) (by region),
          spells_across singles'.2.2 work3 (length _) (by region)⟩
      have doubles' : Doubles (r 10) tx.body mem₅ :=
        ⟨(work3.read (by region)).trans doubles.1,
          spells_across doubles.2.1 work3 (Sha256.sha256d_length _) (by region),
          spells_across doubles.2.2.1 work3 (Sha256.sha256d_length _) (by region),
          spells_across doubles.2.2.2 work3 (Sha256.sha256d_length _) (by region)⟩
      exact leads_done site frame saved changes zeros room (both.trans (work_spent work3)) y2 y20
        rest3 (fun _ => segwit_hashes doubles') (fun _ => taproot_hashes singles'' spent)
  · refine (leads_plainSingles frame v2 v9 v19).bind fun a h => ?_
    obtain ⟨apc, w, mem₃⟩ := a
    obtain ⟨rfl, work1, singles, keeps1, w8⟩ := h
    dsimp only at work1 singles keeps1 w8 ⊢
    have w2 : w 2 = r 2 - 128#64 := (keeps1 2 (by decide)).trans v2
    have w9 : w 9 = r 10 := (keeps1 9 (by decide)).trans v9
    have w20 : w 20 = cell := (keeps1 20 (by decide)).trans v20
    have rest1 : Keeps [3, 4, 25, 26, 27] w r := fun j mem =>
      (keeps1 j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 9, 20, 25, 26, 27] by decide)
        mem)).trans (rest j mem)
    have frame1 := frame.across work1
    refine (leads_spent frame1 w2 w8 w9).bind fun e h => ?_
    obtain ⟨epc, y, mem₅⟩ := e
    obtain ⟨rfl, work3, spent, keeps3⟩ := h
    dsimp only at work3 spent keeps3 ⊢
    have y2 : y 2 = r 2 - 128#64 := (keeps3 2 (by decide)).trans w2
    have y20 : y 20 = cell := (keeps3 20 (by decide)).trans w20
    have rest3 : Keeps [3, 4, 25, 26, 27] y r := fun j mem =>
      (keeps3 j ((show [3, 4, 25, 26, 27] ⊆ [2, 3, 4, 20, 25, 26, 27] by decide)
        mem)).trans (rest1 j mem)
    have sd := frame.apart.1
    have stack := frame.stack
    have data := frame.data
    have length : ∀ y : List UInt8, (Sha256.sha256 y).length = 32 := Sha256.sha256_length
    have singles' : Singles (r 10) tx.body mem₅ :=
      ⟨spells_across singles.1 work3 (length _) (by region),
        spells_across singles.2.1 work3 (length _) (by region),
        spells_across singles.2.2 work3 (length _) (by region)⟩
    exact leads_done site frame saved changes zeros room (work1.trans (work_spent work3)) y2 y20
      rest3 (fun uses => absurd uses noSegwit) (fun _ => taproot_hashes singles' spent)
  · exact leads_done site frame saved changes zeros room .refl v2 v20 rest
      (fun uses => absurd uses noSegwit) (fun uses => absurd uses noTaproot)

end BtcLean.Impl.ISA.RV64.Chain
