import BtcLean.Impl.ISA.X86.Chain.OutsideCalls
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Compute
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Entry
import BtcLean.Impl.ISA.X86.Chain.Scripts.Init.Scan
import BtcLean.Impl.ISA.X86.Chain.Scripts.PreparesData

/-!
  # `PrecomputedTransactionData::Init` of Core on x86-64

  Core computes the hashes of a transaction once, before it checks the scripts
  of the inputs. The function looks at the witnesses and the spent scripts,
  and hashes what the signature versions that occur need.

  Checked claims:
  * `preparesData`: the machine code returns with the spent outputs in the data
    object, and with the hashes of BIP143 and of BIP341 whenever an input needs
    them.

  Limits: the theorem is about the call with `force` false. It assumes that the
  code of `Init` and of the hasher is linked and that the library serves SHA-256.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Serialize (encodeElems)
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Spells spells_across Singles Doubles Spent SegwitHashes
  TaprootHashes UsesSegwit UsesTaproot changes_frozen witnessStacks)
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.ShaReply (argument)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs b : Word}
  {m m₀ mem₁ mem : Memory} {r u : Nat → Word} {f g : Flags} {tx : Tx} {coins : List Coin}
  {outs : List (List UInt8 × Word)}

private theorem argument_spells {d : Word} {bytes : List UInt8} (h : Spells d bytes m)
    (length : bytes.length = 32) : argument m d 32#64 = bytes :=
  BtcLean.Impl.ISA.ShaReply.reads (by rw [length]) (by omega) h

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
private theorem leads_done (site : InitSite p lib H fs r tx coins b outs m)
    (frame : InitFrame p lib H fs r b tx coins outs mem₁)
    (words : InitSaved r (readLE m (fs + 40#64) 8) mem₁)
    (entry : Changes [(r 4 - 120#64, 120), (r 7 + 264#64, 25), (r 2, 24)] m mem₁)
    (zeros : Zeros mem₁ (r 2) 24)
    (third : readLE mem₁ (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length))
    (work : Changes (initWork r) mem₁ mem) (df : Forward u) (u4 : u 4 = r 4 - 120#64)
    (segwit : UsesSegwit tx coins → SegwitHashes (r 7) tx.body mem)
    (taproot : UsesTaproot tx coins → TaprootHashes (r 7) tx.body (coins.map (·.output)) mem) :
    Leads p lib ⟨coreAMD64InitDataBase + 539#64, u, g, mem, fs⟩
      (Handed H ⟨coreAMD64InitDataBase, r, f, m, fs⟩ (initRanges r) fun _ heap =>
        Changes (initRanges r) m heap ∧ readLE heap (r 7 + 264#64) 8 = b ∧
          readLE heap (r 7 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE heap (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
          readLE heap (r 7 + 288#64) 1 = 1#64 ∧ Zeros heap (r 2) 24 ∧
          (UsesSegwit tx coins → SegwitHashes (r 7) tx.body heap) ∧
          (UsesTaproot tx coins →
            TaprootHashes (r 7) tx.body (coins.map (·.output)) heap)) := by
  have stack := site.stack
  have data := site.data
  have header := site.header
  have after := frame.across work
  have total : Changes (initRanges r) m mem :=
    (show Changes (initRanges r) m mem₁ by region).trans (by region)
  have frozen : Frozen (user p) m mem := by
    refine changes_frozen (p := user p) total fun g member => ?_
    simp only [initRanges, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact stack.write
    · exact data.write
    · exact header.write
  have same : readLE mem (fs + 40#64) 8 = readLE m (fs + 40#64) 8 :=
    (RV64.Chain.Given.mk site.host.guard site.host.guardFixed :
      RV64.Chain.Given (user p) 8 (fs + 40#64, 8)).first frozen 8 (by omega)
  obtain ⟨stackData, rest⟩ := List.pairwise_cons.mp site.gaps
  obtain ⟨dataRest, _⟩ := List.pairwise_cons.mp rest
  have sd : Apart (r 4 - 65544#64, 65552) (r 7, 296) := stackData _ (.head _)
  have sh : Apart (r 4 - 65544#64, 65552) (r 2, 24) := stackData _ (.tail _ (.head _))
  have dh : Apart (r 7, 296) (r 2, 24) := dataRest _ (.head _)
  have words' : InitSaved r (readLE mem (fs + 40#64) 8) mem := by
    obtain ⟨canary, s3, s5, s12, s13, s14, s15⟩ := words
    refine ⟨(work.read (by region)).trans (canary.trans same.symm), ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals refine (work.read (by region)).trans ?_
    all_goals assumption
  have link : readLE mem (r 4) 8 = readLE m (r 4) 8 := total.read (by region)
  have room : readLE mem (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) :=
    (work.read (by region)).trans third
  have cleared : Zeros mem (r 2) 24 := fun i lt =>
    (work.byte (a := r 2) (n := 24) (by region) lt).trans (zeros i lt)
  have own : ∀ g ∈ initRanges r, H.Owned m g.1 g.2 := by
    intro g member
    simp only [initRanges, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact site.stackTaken.head 65544 (by omega)
    · exact site.dataTaken
    · exact site.headerTaken
  refine (leads_exit after.host after.codes (link.symm ▸ site.link) stack site.top words' df
    u4).mono fun t h => ?_
  obtain ⟨pc, top, kept, tls, forward, same'⟩ := h
  refine ⟨⟨pc.trans link, top, kept, tls, forward⟩, ?_, ?_⟩
  · rw [same']
    exact Heap.Keeps.changes total own
  · rw [same']
    exact ⟨total, after.first, after.last, room, after.ready, cleared, segwit, taproot⟩

/-- `Init` moves the spent outputs into the data object and computes the hashes
that the signature versions of the transaction need. The code of the function
and of the hasher is linked, and the library serves SHA-256. -/
theorem preparesData (codes : Linked p CoreInitAMD64.image m₀) (hasher : Linked p hasherImage m₀)
    (cover : lib.Covers (CoreSha.library p)) : PreparesData lib H m₀ := by
  intro r f fs tx coins b outs m kept site
  refine (leads_entry site (codes.frozen kept) (hasher.frozen kept) cover).bind fun t entry => ?_
  obtain ⟨tpc, u, g, mem₁, fs'⟩ := t
  dsimp only at entry ⊢
  obtain ⟨rfl, rfl, df, changes, zeros, frame, room, words, u0, u1, u2, u4, u5, u6, u12, u13,
    u15⟩ := entry
  have few : coins.length < 2 ^ 31 := by
    have := site.fit.many
    have := site.count
    have : largeLimit = 268435456 := rfl
    omega
  have some : 0 < coins.length := site.count ▸ site.fit.some
  have witness : ∀ i < coins.length, RV64.Chain.StackAt (user p)
      (readLE mem₁ (r 6) 8 + 80#64 + BitVec.ofNat 64 (104 * i)) (tx.inputWitness i) mem₁ := by
    intro i lt
    have length : (witnessStacks tx).length = coins.length := by
      rw [witnessStacks, List.length_map, List.length_range, site.count]
    have row := frame.object.witness.at (i := i) (by omega)
    simpa only [witnessStacks, List.getElem_map, List.getElem_range] using row
  have start : readLE mem₁ (r 6) 8 = readLE m (r 6) 8 := by
    have data := site.data
    have stack := site.stack
    have header := site.header
    have frozen : Frozen (user p) m mem₁ := by
      refine changes_frozen (p := user p) changes fun g member => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 4 - 120#64, 120))
      · exact Owned.write (by region : Owned (reads p) (writes p) 8 (r 7 + 264#64, 25))
      · exact header.write
    exact site.object.object.first frozen 8 (by omega)
  refine (leads_inputScan frame.codes frame.outputs frame.scripts witness
    (by rw [u12]; exact frame.data) (by rw [u12]; exact frame.ready) some few df
    (by rw [u0, start]) u1 u2 u6 u13 u15).bind fun s scan => ?_
  obtain ⟨spc, v, g', mem₂, fs''⟩ := s
  obtain ⟨same, rfl, forward, keeps, exit⟩ := scan
  dsimp only at same forward keeps exit ⊢
  subst mem₂
  have v4 : v 4 = r 4 - 120#64 := (keeps 4 (by decide)).trans u4
  have v5 : v 5 = r 6 := (keeps 5 (by decide)).trans u5
  have v12 : v 12 = r 7 := (keeps 12 (by decide)).trans u12
  rcases exit with ⟨rfl, noSegwit, noTaproot⟩ | ⟨rfl, seg, tap, v3, v15, segwit, taproot⟩
  · exact leads_done site frame words changes zeros room .refl forward v4
      (fun uses => absurd uses noSegwit) (fun uses => absurd uses noTaproot)
  refine from_there (leads_singles frame forward v4 v5 v12) fun w g₁ mem₃ h => ?_
  obtain ⟨work1, singles, forward1, w4, w13, keeps1⟩ := h
  have w3 : w 3 = v 3 := keeps1 3 (by decide)
  have w12 : w 12 = r 7 := (keeps1 12 (by decide)).trans v12
  have w15 : w 15 = v 15 := keeps1 15 (by decide)
  have frame1 := frame.across work1
  have sd := frame.apart.1
  have stack := frame.stack
  have data := frame.data
  have length : ∀ y : List UInt8, (Sha256.sha256 y).length = 32 := Sha256.sha256_length
  -- From `+523` on, with the BIP143 hashes there if an input needs them.
  have rest : ∀ (x : Nat → Word) (g₂ : Flags) (mem₄ : Memory),
      Changes (initWork r) mem₁ mem₄ → Singles (r 7) tx.body mem₄ →
      (UsesSegwit tx coins → Doubles (r 7) tx.body mem₄) → Forward x → x 4 = r 4 - 120#64 →
      x 12 = r 7 → x 13 = r 4 - 104#64 → (x 15).setWidth 8 = (if tap then 1#8 else 0#8) →
      Leads p lib ⟨coreAMD64InitDataBase + 523#64, x, g₂, mem₄, fs''⟩
        (Handed H ⟨coreAMD64InitDataBase, r, f, m, fs''⟩ (initRanges r) fun _ heap =>
          Changes (initRanges r) m heap ∧ readLE heap (r 7 + 264#64) 8 = b ∧
            readLE heap (r 7 + 272#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 7 + 280#64) 8 = b + BitVec.ofNat 64 (40 * coins.length) ∧
            readLE heap (r 7 + 288#64) 1 = 1#64 ∧ Zeros heap (r 2) 24 ∧
            (UsesSegwit tx coins → SegwitHashes (r 7) tx.body heap) ∧
            (UsesTaproot tx coins →
              TaprootHashes (r 7) tx.body (coins.map (·.output)) heap)) := by
    intro x g₂ mem₄ work singles4 doubles forward4 x4 x12 x13 x15
    have frame4 := frame.across work
    have code' := frame4.codes .initData
    have ready := frame4.ready
    x_run code' 539 632
    refine leads_branch (fun zero => ?_) fun one => ?_
    · have noTaproot : ¬UsesTaproot tx coins := fun uses => by
        rw [x15, taproot uses] at zero
        exact absurd zero (by decide)
      exact leads_done site frame words changes zeros room work forward4 x4
        (fun uses => segwit_hashes (doubles uses)) (fun uses => absurd uses noTaproot)
    have object := frame4.data
    x_run code' 539 632
    refine leads_branch (fun no => ?_) fun _ => ?_
    · rw [frame.ready] at no
      exact absurd no (by decide)
    refine from_there (leads_spent frame4 forward4 (by x_fact) (by x_fact) (by x_fact))
      fun y g₃ mem₅ h => ?_
    obtain ⟨work5, spent, forward5, y4, -⟩ := h
    have all : Changes (initWork r) mem₁ mem₅ := work.trans (changes_spent work5)
    have singles5 : Singles (r 7) tx.body mem₅ :=
      ⟨spells_across singles4.1 work5 (length _) (by region),
        spells_across singles4.2.1 work5 (length _) (by region),
        spells_across singles4.2.2 work5 (length _) (by region)⟩
    refine leads_done site frame words changes zeros room all forward5 y4 (fun uses => ?_)
      fun _ => taproot_hashes singles5 spent
    have d := doubles uses
    exact segwit_hashes ⟨(work5.read (by region)).trans d.1,
      spells_across d.2.1 work5 (Sha256.sha256d_length _) (by region),
      spells_across d.2.2.1 work5 (Sha256.sha256d_length _) (by region),
      spells_across d.2.2.2 work5 (Sha256.sha256d_length _) (by region)⟩
  have code' := frame1.codes .initData
  x_run code' 523 839
  refine leads_branch (fun zero => ?_) fun one => ?_
  · have noSegwit : ¬UsesSegwit tx coins := fun uses => by
      rw [v3, segwit uses] at zero
      exact absurd zero (by decide)
    exact rest _ _ _ work1 singles (fun uses => absurd uses noSegwit) forward1 w4 w12 w13
      (by rw [w15, v15])
  refine from_there (leads_doubles frame1 forward1 w4 w12 w13 singles) fun d g₂ mem₄ h => ?_
  obtain ⟨work2, doubles, forward2, d4, d13, keeps2⟩ := h
  have d12 : d 12 = r 7 := (keeps2 12 (by decide)).trans w12
  have d15 : d 15 = v 15 := (keeps2 15 (by decide)).trans w15
  have singles' : Singles (r 7) tx.body mem₄ :=
    ⟨spells_across singles.1 work2 (length _) (by region),
      spells_across singles.2.1 work2 (length _) (by region),
      spells_across singles.2.2 work2 (length _) (by region)⟩
  exact rest _ _ _ (work1.trans (changes_doubles work2)) singles' (fun _ => doubles) forward2 d4
    d12 d13 (by rw [d15, v15])

end BtcLean.Impl.ISA.X86.Chain
