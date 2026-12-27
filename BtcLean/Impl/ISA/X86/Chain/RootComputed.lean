import BtcLean.Impl.ISA.RV64.Chain.HashWords
import BtcLean.Impl.ISA.X86.Chain.BlockLeaves
import BtcLean.Impl.ISA.X86.Chain.MerkleScan
import BtcLean.Impl.ISA.X86.Chain.RootFrame
import BtcLean.Impl.ISA.X86.Chain.RootFrame.RootStage

/-!
  # The root in CheckMerkleRoot of Core on x86-64

  Checked claims:
  * `rootEnter`: the start of the function. A block with the flag needs no further work.
  * `rootAsked`: the function computes the root of the transactions.
  * `rootCompared`: it compares the root with the header.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain (BlockSite Finished HeaderAt Later Since TxsAt rootCost
  Spells changes_frozen fixed_copy taken_part shown_slice part_slice hash_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {b : BtcLean.Block} {fs : Word}
  {r u : Nat → Word} {m mid heap : Memory} {f g : Flags} {post : State → Prop}

set_option maxRecDepth 65536 in
/-- The start of the function. -/
theorem rootEnter (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image m)
    (site : RootCheckSite p H b r m)
    (yes : ∀ u g mid, readLE m (r 7 + 106#64) 1 ≠ 0#64 → RootSaved p fs r m mid →
      Changes [(r 4 - 4616#64, 4616)] m mid → u 4 = r 4 - 168#64 → u 12 = 1#64 →
      Keeps [14, 15] u r → Forward u →
      Leads p lib ⟨coreAMD64CheckMerkleRootBase + 45#64, u, g, mid, fs⟩ post)
    (no : ∀ u g mid, readLE m (r 7 + 106#64) 1 = 0#64 → RootSaved p fs r m mid →
      Changes [(r 4 - 4616#64, 4616)] m mid → u 4 = r 4 - 168#64 → u 12 = 0#64 → u 7 = r 7 →
      u 6 = r 6 → Keeps [14, 15] u r → Forward u →
      Leads p lib ⟨coreAMD64CheckMerkleRootBase + 88#64, u, g, mid, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase, r, f, m, fs⟩ post := by
  have df := site.df
  have stack := site.stack
  have top := site.top
  have own : Owned (reads p) (writes p) 1 (r 7 + 106#64, 1) := site.flag.own
  have gap := site.flagGap
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .checkMerkleRoot
  obtain ⟨x, flag, small⟩ : ∃ x, readLE m (r 7 + 106#64) 1 = x ∧ x.toNat < 256 :=
    ⟨_, rfl, by rw [readLE_toNat _ _ (by decide)]; exact number_lt m _ 1⟩
  rw [flag] at yes no
  x_run code' 45 88
  refine leads_branch (fun zero => ?_) fun some => ?_
  · have zero : x = 0#64 := by bv_omega
    subst zero
    refine no _ _ _ rfl ?_ (by region) ?_ ?_ ?_ ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
    · x_fact
      rfl
    · x_fact
    · x_fact
    · x_keeps
    · x_fact
  · x_run code' 45
    refine yes _ _ _ (fun zero => some (by rw [zero]; rfl)) ?_ (by region) ?_ ?_ ?_ ?_
    · constructor <;> x_fact
    · x_fact
    · x_fact
    · x_keeps
    · x_fact

set_option maxRecDepth 65536 in
/-- The computation of the root. -/
theorem rootAsked (host : Host p lib fs) (cover : RootCheckCover p lib H)
    (site : RootCheckSite p H b r m) (saved : RootSaved p fs r m mid)
    (old : Changes [(r 4 - 4616#64, 4616)] m mid)
    (room : ∃ k, H.room m (k + rootCost b.txs.val.length)) (u4 : u 4 = r 4 - 168#64)
    (u12 : u 12 = 0#64) (u7 : u 7 = r 7) (u6 : u 6 = r 6) (kept : Keeps [14, 15] u r)
    (df : Forward u) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 88#64, u, g, mid, fs⟩
      (Reached (coreAMD64CheckMerkleRootBase + 112#64) fs fun q heap =>
        RootStage p H fs b.txs.val r m q heap ∧ HeaderAt (user p) (r 7) b.header heap ∧
          Spells (r 4 - 152#64) (computeMerkleRoot (b.txs.val.map Tx.txid)).1.bytes heap) := by
  have stack := site.stack
  have stackTaken := site.stackTaken
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have same := changes_frozen (p := user p) old (by simpa using stack.write)
  have header := site.header.frozen same
  have txs := site.txs.frozen same
  have later : Later (user p) m mid := same
  obtain ⟨code, back, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .checkMerkleRoot
  x_run code'
  refine leads_pause (known := fun out => Changes [(r 4 - 4616#64, 4616)] mid out ∧
    RootSaved p fs r m out ∧ readLE out (r 4 - 176#64) 8 = 4134768#64) ⟨by region, ?_, by x_fact⟩ ?_
  · constructor <;> x_fact
  clear code' code back s13 s12 s5 s3 sg header txs later same
  rintro out ⟨stores, saved, ret⟩
  replace old := old.trans stores
  clear stores
  have same := changes_frozen (p := user p) old (by simpa using stack.write)
  have header := site.header.frozen same
  have txs := site.txs.frozen same
  have later : Later (user p) m out := same
  clear same
  have before : Since H [] [(r 4 - 4616#64, 4616)] 0 m out :=
    .changes old (by simpa using taken_part stackTaken (by region))
  have taken := before.owned stackTaken
  refine leads_known (known := fun w => w 4 = r 4 - 176#64 ∧ w 7 = r 4 - 152#64 ∧
    w 6 = r 7 ∧ w 2 = r 4 - 153#64 ∧ w 3 = r 7 ∧ w 5 = r 6 ∧ w 12 = 0#64 ∧
    Keeps [14, 15] w r ∧ Forward w) ⟨by x_fact, by x_fact, by x_fact, by x_fact, by x_fact,
    by x_fact, by x_fact, by x_keeps, by x_fact⟩ ?_
  rintro w ⟨w4, w7, w6, w2, w3, w5, w12, kept, df⟩
  have top : w 4 - 4440#64 = r 4 - 4616#64 := by rw [w4, BitVec.sub_sub]; rfl
  have link : Canonical (readLE out (w 4) 8) := by
    rw [w4, ret, Wide.Canonical]
    decide
  have site' : LeavesSite p H 4448 b.txs.val w out := by
    refine ⟨link, df, rfl, ?_, ?_, ?_, site.small, ?_⟩
    · rw [leaves_top, top]
      change Owned (reads p) (writes p) _ _
      region
    · rw [leaves_top, top]
      change RV64.Chain.Places _ _ _ (w 7) (w 2) _
      rw [w7, w2]
      refine ⟨taken.head 4448 (by decide), ?_, taken_part taken (by region), by region,
        .inr ⟨?_, taken_part taken (by region), by region, by region⟩⟩
      all_goals
        change Owned (reads p) (writes p) _ _
        region
    · change TxsAt _ (w 6 + 80#64) _ _
      rwa [w6]
    · obtain ⟨k, all⟩ := room
      refine ⟨k, before.room _ ?_⟩
      rwa [rootCost, Nat.add_comm (units _), ← Nat.add_assoc, Nat.add_right_comm] at all
  x_heap (leads_txRoot (r := w) host saved.code cover.toMerkleCover site') with q fin same keeps
    ⟨_, done⟩
  rw [show w 4 + 18446744073709547176#64 = r 4 - 4616#64 by rw [w4]; bv_omega, w7, w2] at done
  have asked := host.live (show Shown (reads p) 1 (r 4 - 153#64, 1) by region)
  have root := done.root
  have mutated := done.flag asked
  have next := done.since
  replace saved := saved.copied host same
    (next.copy (taken_part taken (by region)) (by simpa using ⟨by region, by region, by region⟩))
  have step : Since H [] [(r 4 - 4616#64, 4616)] (rootCost b.txs.val.length) m fin :=
    (before.trans next (by simp) (by simpa using ⟨.inl (by region), .inl (by region),
      .inl (by region)⟩)).less (by omega)
  refine reached ⟨⟨saved, ?_, by x_fact, by assumption, step, mutated⟩, by assumption, root⟩
  constructor
  case kept => x_keeps
  all_goals x_fact

set_option maxRecDepth 65536 in
/-- The comparison with the header. -/
theorem rootCompared {x : Hash256} (site : RootCheckSite p H b r m)
    (stage : RootStage p H fs b.txs.val r m u heap) (header : HeaderAt (user p) (r 7) b.header heap)
    (root : Spells (r 4 - 152#64) x.bytes heap)
    (same : ∀ v g, x = b.header.merkleRoot → RootStage p H fs b.txs.val r m v heap →
      Leads p lib ⟨coreAMD64CheckMerkleRootBase + 320#64, v, g, heap, fs⟩ post)
    (differs : ∀ v g, x ≠ b.header.merkleRoot → RootStage p H fs b.txs.val r m v heap →
      Leads p lib ⟨coreAMD64CheckMerkleRootBase + 162#64, v, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64CheckMerkleRootBase + 112#64, u, g, heap, fs⟩ post := by
  have stack := site.stack
  have ⟨object, _, _, wanted, _, _, _⟩ := header
  have left : Shown (reads p) 1 (r 7 + 36#64, 32) :=
    shown_slice object.shown (o := 36) (by decide)
  have words := hash_words wanted root
  simp only [subLiteral, addLiterals, BitVec.add_assoc] at words
  obtain ⟨saved, ⟨u4, u5, u12, kept, df⟩, u3, later, step, mutated⟩ := stage
  have code' := saved.code .checkMerkleRoot
  x_run code' 162 320
  simp only [xor_both]
  have known (v w : Word) : RootStage p H fs b.txs.val r m (put (put u 2 v) 0 w) heap := by
    refine ⟨saved, ?_, by x_fact, later, step, mutated⟩
    constructor
    case kept => x_keeps
    all_goals x_fact
  refine leads_branch (fun ⟨two, one⟩ => ?_) fun no =>
    differs _ _ (fun eq => no ⟨(words.mp eq.symm).2.1, (words.mp eq.symm).1⟩) (known _ _)
  x_run code' 162 320
  simp only [xor_both]
  refine leads_branch (fun ⟨four, three⟩ => ?_) fun no => ?_
  · exact same _ _ (words.mpr ⟨one, two, three, four⟩).symm (known _ _)
  · exact differs _ _ (fun eq => no ⟨(words.mp eq.symm).2.2.2, (words.mp eq.symm).2.2.1⟩)
      (known _ _)

end BtcLean.Impl.ISA.X86.Chain
