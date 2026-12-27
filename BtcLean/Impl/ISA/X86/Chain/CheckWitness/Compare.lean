import BtcLean.Impl.ISA.RV64.Chain.CheckWitness.Compare
import BtcLean.Impl.ISA.X86.Chain.CheckWitness.Nonce
import BtcLean.Impl.ISA.X86.Chain.WitnessLeaves

/-!
  # The comparison of the commitment in CheckWitnessMalleation of Core on x86-64

  Checked claims:
  * `rooted`: the code computes the witness root.
  * `compared`: the code compares the hash with the bytes in the output.
-/

namespace BtcLean.Impl.ISA.X86.Chain.CheckWitness

open BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.RV64.Chain (Later Since Spells TxsAt hash_words rootCost
  shown_slice taken_part)
open BtcLean.Impl.ISA.RV64.Chain.CheckWitness (Item output_offset without_flag)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {m heap : Memory}
  {r u : Nat → Word} {fs d e : Word} {tx : Tx} {c k segwit height : Nat} {v : Bytes 32}
  {b : BtcLean.Block} {post : State → Prop} {h : Hash256} {g : Flags}

/-- The index as a number of 64 bits. -/
theorem index_wide (small : k < 2 ^ 31) :
    ((indexWord k).setWidth 32).signExtend 64 = BitVec.ofNat 64 k := by
  apply BitVec.eq_of_toInt_eq
  rw [indexWord, BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq,
    BitVec.toInt_signExtend_of_le (by decide), BitVec.ofInt_natCast]
  rw [BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega),
    BitVec.toInt_eq_toNat_of_lt (by simp only [BitVec.toNat_ofNat]; omega)]
  simp only [BitVec.toNat_ofNat]
  omega

set_option maxRecDepth 65536 in
/-- The witness root. -/
theorem rooted (site : Site p H segwit height b r m) (host : Host p lib fs)
    (cover : MerkleCover p lib H) (stage : Stage p H fs c r m u heap) (small : k < 2 ^ 31)
    (u12 : u 12 = indexWord k) (u13 : u 13 = e) (item : Item (user p) tx e v heap)
    (some : 0 < b.txs.val.length)
    (room : ∃ j, H.room m (j + (c + rootCost b.txs.val.length)))
    (next : ∀ u g heap, Stage p H fs (c + rootCost b.txs.val.length) r m u heap →
      u 12 = BitVec.ofNat 64 k → u 13 = e → Item (user p) tx e v heap → u 15 = r 4 - 312#64 →
      u 14 = r 4 - 216#64 → Spells (r 4 - 312#64) b.witnessRoot.bytes heap →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 637#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 611#64, u, g, heap, fs⟩ post := by
  have store (S : List (Word × Nat)) (mid : Memory) :=
    stage.store (S := S) (mid := mid) site.stackTaken site.stateGap
  have stack := site.stack
  have stackTaken := site.stackTaken
  have stateGap := site.stateGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have txs := site.txs.frozen stage.later
  obtain ⟨saved, ⟨u3, u4, u5, df⟩, later, first, fresh⟩ := stage
  have ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkWitnessMalleation
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 336#64, 8)] heap out ∧
    InsertSaved p fs r m out ∧ readLE out (r 4 - 336#64) 8 = 4151629#64 ∧ Later (user p) m out ∧
    TxsAt (user p) (r 7 + 80#64) b.txs.val out ∧ Item (user p) tx e v out)
    ⟨by region, ?_, by x_fact, by assumption, by assumption, by assumption⟩ ?_
  · constructor <;> x_fact
  clear code' code back s15 s14 s13 s12 s5 s3 sg saved later item txs
  rintro out ⟨stores, saved, ret, later, txs, item⟩
  obtain ⟨before, fresh⟩ := store _ _ stores (by simpa using by region)
  clear stores store first
  have taken := before.owned stackTaken
  refine leads_known (known := fun w => w 4 = r 4 - 336#64 ∧ w 7 = r 4 - 312#64 ∧
    w 6 = r 7 ∧ w 2 = 0#64 ∧ w 3 = r 2 ∧ w 5 = r 7 ∧ w 12 = BitVec.ofNat 64 k ∧ w 13 = e ∧
    w 14 = r 4 - 216#64 ∧ w 15 = r 4 - 312#64 ∧ Forward w) ⟨by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_fact, ?_, by x_fact, by x_fact, by x_fact, by x_fact⟩ ?_
  · simp only [↓readPut]
    rw [← index_wide small, indexWord, BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq]
  rintro w ⟨w4, w7, w6, w2, w3, w5, w12, w13, w14, w15, df⟩
  have top : w 4 - 4472#64 = r 4 - 4808#64 := by rw [w4, BitVec.sub_sub]; rfl
  have link : Canonical (readLE out (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  have site' : LeavesSite p H 4480 b.txs.val w out := by
    refine ⟨link, df, rfl, ?_, ?_, ?_, site.few, ?_⟩
    · rw [wtx_top, top]
      change Owned (reads p) (writes p) _ _
      region
    · rw [wtx_top, top]
      change RV64.Chain.Places _ _ _ (w 7) (w 2) _
      rw [w7, w2]
      refine ⟨taken_part taken (show Part (r 4 - 4808#64, 4480) _ by region), ?_,
        taken_part taken (by region), by region, .inl rfl⟩
      change Owned (reads p) (writes p) _ _
      region
    · change TxsAt _ (w 6 + 80#64) _ _
      rwa [w6]
    · obtain ⟨j, all⟩ := before.left room
      exact ⟨j, by rwa [rootCost, ← Nat.add_assoc] at all⟩
  x_heap (leads_wtxRoot (r := w) host saved.code cover site' some) with q fin same keeps
    ⟨_, done⟩
  rw [show w 4 + 18446744073709547144#64 = r 4 - 4808#64 by rw [w4]; bv_omega, w7, w2] at done
  have root := done.root
  have next' := without_flag done
  replace saved := saved.copied host same
    (next'.copy (taken_part taken (by region)) (by simpa using ⟨by region, by region⟩))
  replace fresh := fresh.since next' (by
    simpa using ⟨stateGap.mono (by region), stateGap.mono (by region)⟩)
  rw [computeMerkleRoot_fst, computeRoot_eq_root] at root
  refine next _ _ fin ⟨saved, ⟨by x_fact, by x_fact, by x_fact, by x_fact⟩, by assumption,
    before.trans next' (by simp) ?_, fresh⟩ (by x_fact) (by x_fact) item (by x_fact) (by x_fact)
    root
  simpa using ⟨.inl (.inr (by region)), .inl (.inr (by region))⟩

/-- The slice of a script as a hash. -/
theorem slice_words {a t : Word} {s : List UInt8} (one : Spells a h.bytes heap)
    (two : Spells t s heap) (long : 38 ≤ s.length) :
    h.val = (s.drop 6).take 32 ↔ readLE heap a 8 = readLE heap (t + 6#64) 8 ∧
      readLE heap (a + 8#64) 8 = readLE heap (t + 6#64 + 8#64) 8 ∧
      readLE heap (a + 16#64) 8 = readLE heap (t + 6#64 + 16#64) 8 ∧
      readLE heap (a + 24#64) 8 = readLE heap (t + 6#64 + 24#64) 8 := by
  have size : ((s.drop 6).take 32).length = 32 := by simp; omega
  have other : Spells (t + 6#64) (Hash256.bytes ⟨(s.drop 6).take 32, size⟩) heap := by
    intro i lt
    have lt : i < 32 := size ▸ lt
    rw [show t + 6#64 + BitVec.ofNat 64 i = t + BitVec.ofNat 64 (6 + i) by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add], two (6 + i) (by omega)]
    simp only [Hash256.bytes]
    simp
  exact Subtype.ext_iff.symm.trans (hash_words one other)

/-- The offset of an output. -/
theorem output_place {a : Word} : a + (BitVec.ofNat 64 k + BitVec.ofNat 64 k <<< 2) <<< 3 =
    a + BitVec.ofNat 64 (40 * k) := by
  rw [BitVec.add_comm (BitVec.ofNat 64 k), output_offset]

set_option maxRecDepth 65536 in
/-- The comparison. -/
theorem compared {xs : List Tx} {x : TxOut} (site : Site p H segwit height b r m)
    (stage : Stage p H fs c r m u heap) (txs : b.txs.val = tx :: xs)
    (lt : k < tx.body.outputs.val.length) (chosen : tx.body.outputs.val[k] = x)
    (passes : x.isCoreWitnessCommitment = true) (u12 : u 12 = BitVec.ofNat 64 k)
    (hash : Spells (r 4 - 312#64) h.bytes heap)
    (bad : ∀ u g, Stage p H fs c r m u heap →
      h.val ≠ (x.scriptPubKey.code.val.drop 6).take 32 →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 843#64, u, g, heap, fs⟩ post)
    (good : ∀ u g, Stage p H fs c r m u heap →
      h.val = (x.scriptPubKey.code.val.drop 6).take 32 →
      Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 834#64, u, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckWitnessMalleationBase + 752#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have vector := site.txs.frozen stage.later
  rw [txs] at vector
  obtain ⟨⟨shown, fixed⟩, a, first, _, _, ⟨⟨shown1, fixed1⟩, d, ptr, object⟩, _⟩ := vector
  obtain ⟨⟨shown2, fixed2⟩, _, _, ⟨_, start, first2, _, room, rows⟩, _, _, _, _, _⟩ := object
  have row := rows.at lt
  rw [chosen] at row
  obtain ⟨o, at_⟩ : ∃ o, start + BitVec.ofNat 64 (40 * k) = o := ⟨_, rfl⟩
  rw [at_] at row
  obtain ⟨⟨shown3, fixed3⟩, _, script⟩ := row
  have fits := script.small
  obtain ⟨t, text, place⟩ := script.place
  have long : 38 ≤ x.scriptPubKey.code.val.length := by
    unfold TxOut.isCoreWitnessCommitment at passes
    simp only [Bool.and_eq_true, decide_eq_true_eq] at passes
    exact passes.1.1.1.1.1.1
  have words := slice_words hash text.same long
  have source : Shown (reads p) 1 (t + 6#64, 32) :=
    shown_slice text.given.shown (o := 6) (by omega)
  simp only [subLiteral, addLiterals, BitVec.add_assoc] at words
  change Shown (reads p) 8 _ at shown shown1 shown2 shown3
  have still (w : Nat → Word) (keeps : Keeps [3, 4, 5, 48] w u) : Stage p H fs c r m w heap :=
    { stage with regs := stage.regs.keep keeps (by decide) }
  obtain ⟨u3, u4, u5, df⟩ := stage.regs
  have code' := stage.saved.code .checkWitnessMalleation
  rcases place with ⟨_, small, _⟩ | ⟨size, ptr3⟩
  · omega
  simp only [BitVec.add_assoc, addLiterals] at size
  x_run code' 771
  rw [output_place, at_]
  x_run code' 789
  rw [BitVec.toNat_setWidth, toNat_small (by omega), Nat.mod_eq_of_lt (by omega)]
  refine leads_branch (fun no => absurd no (by omega)) fun _ => ?_
  x_run code' 789
  x_run code' 834 843
  simp only [xor_both]
  refine leads_branch (fun ⟨two, one⟩ => ?_) fun no => ?_
  swap
  · exact bad _ _ (still _ (by clear * -; x_keeps)) fun eq =>
      no ⟨(words.mp eq).2.1, (words.mp eq).1⟩
  x_run code' 834 843
  simp only [xor_both]
  refine leads_branch (fun ⟨four, three⟩ => ?_) fun no => ?_
  · exact good _ _ (still _ (by clear * -; x_keeps)) (words.mpr ⟨one, two, three, four⟩)
  · exact bad _ _ (still _ (by clear * -; x_keeps)) fun eq =>
      no ⟨(words.mp eq).2.2.2, (words.mp eq).2.2.1⟩

end BtcLean.Impl.ISA.X86.Chain.CheckWitness
