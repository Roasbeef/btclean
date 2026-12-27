import BtcLean.Impl.ISA.RV64.Chain.Leaves
import BtcLean.Impl.ISA.X86.Chain.MerkleStore

/-!
  # A new vector with the leaves of a merkle tree on x86-64

  Core copies the hashes of the transactions into a new block of the heap and gives it to
  `ComputeMerkleRoot`. The facts about the block are the ones of the RV64 proof.

  Checked claims:
  * `MerkleSite.of_view`: the duties of `ComputeMerkleRoot` from the ones on RV64.
  * `leads_leavesRoot`: the call of `ComputeMerkleRoot` with the new vector.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean BtcLean.Merkle BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (Fresh Places Rooted RootSite Hashes rootRanges)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {fs v b c R F : Word}
  {n cap : Nat} {m mid : Memory} {r q : Nat → Word} {g : Flags} {xs : List Hash256}
  {S : Word × Nat}

/-- Replace the registers by a variable of which only the listed facts are known. -/
theorem leads_known {pc : Word} {post : State → Prop} {known : (Nat → Word) → Prop}
    (now : known q) (k : ∀ w, known w → Leads p lib ⟨pc, w, g, m, fs⟩ post) :
    Leads p lib ⟨pc, q, g, m, fs⟩ post := k q now

/-- The return of a block, seen from before the call. The call has changed only the stack. -/
theorem release_before {out fin : Memory} {rs : List (Word × Nat)} {a : Word} {k : Nat}
    (own : H.Owned out S.1 S.2) (old : Changes [S] out mid) (after : H.Release rs mid fin a k)
    (inside : ∀ s ∈ rs, Part s S) : H.Release [S] out fin a k := by
  obtain ⟨taken, block, room⟩ := Heap.same old (by simpa using own)
  refine ⟨fun x mine gap => ?_, fun x mine => after.taken x (taken ▸ mine),
    fun b j live => after.blocks b j (block ▸ live), fun j all => after.room j (room ▸ all)⟩
  have gap := outside_iff.mp gap
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at gap
  refine (after.kept x (taken ▸ mine) (outside_iff.mpr fun s mem hit => ?_)).trans
    (old x (outside_iff.mpr (by simpa using gap.2)))
  rcases List.mem_cons.mp mem with rfl | mem
  · exact gap.1 hit
  · exact gap.2 (inside s mem x hit)

/-- The duties of `ComputeMerkleRoot` in the terms of the RV64 proofs are all duties but the
ones of the calling convention. -/
theorem MerkleSite.of_view (link : Canonical (readLE m (r 4) 8)) (df : Forward r)
    (site : RootSite (user p) H v b n cap (callView r) m) : MerkleSite p H v b n cap r m := by
  obtain ⟨_, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two, three,
    four, five, six, small, r11⟩ := site
  rw [view_stack] at stack stackTaken one two four flag
  exact ⟨link, df, stack, vector, result, flag, stackTaken, vectorTaken, resultTaken, one, two,
    three, four, five, six, small, r11⟩

/-- The call of `ComputeMerkleRoot` with the vector object at `v`. The caller has its stack at
`S` and gets the root at `R` and the flag at `F`. -/
theorem leads_leavesRoot (host : Host p lib fs) (code : Linked p CoreBlockAMD64.image mid)
    (cover : MerkleCover p lib H) (fresh : Fresh (user p) H S c n m mid)
    (places : Places (user p) H S R F m) (link : Canonical (readLE mid (q 4) 8))
    (df : Forward q) (stack : Owned (reads p) (writes p) 16 (q 4 - 4312#64, 4320))
    (inside : Part (q 4 - 4312#64, 4320) S) (vector : Owned (reads p) (writes p) 8 (v, 24))
    (object : Part (v, 24) S) (apart : Apart (q 4 - 4312#64, 4320) (v, 24))
    (small : 64 * n ≤ largeLimit) (q7 : q 7 = R) (q6 : q 6 = v) (q2 : q 2 = F)
    (size : xs.length = n) (row : Hashes c xs mid) (first : readLE mid v 8 = c)
    (last : readLE mid (v + 8#64) 8 = c + BitVec.ofNat 64 (32 * n))
    (full : readLE mid (v + 16#64) 8 = c + BitVec.ofNat 64 (32 * n))
    (room : ∃ k, H.room m (k + units (64 * n) + units (32 * n))) :
    Leads p lib ⟨coreAMD64ComputeMerkleRootBase, q, g, mid, fs⟩
      (Handed H ⟨coreAMD64ComputeMerkleRootBase, q, g, mid, fs⟩ (rootRanges v c n (callView q))
        fun w out => w 0 = R ∧
          ∃ d size, Rooted (user p) H v c n n (callView q) mid xs d size out) := by
  have site := fresh.site (q := callView q) places (view_stack ▸ stack) vector
    (view_stack ▸ inside) object (view_stack ▸ apart) small rfl q7 q6 q2
  subst q7
  exact leads_computeMerkleRoot host code cover (.of_view link df site)
    (fresh.row size row first last full) size (room.imp fun k => fresh.room _)

end BtcLean.Impl.ISA.X86.Chain
