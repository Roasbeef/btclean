import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointAMD64
import BtcLean.Impl.ISA.X86.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.X86.Chain.Go.Tactic

/-!
  # The checkpoints of a BlockChain in btcd on x86-64

  A checkpoint fixes the hash of the block at some height. This is a policy of
  the node and no rule of the consensus. A chain may have no checkpoints.

  Checked claims:
  * `leads_verifyNone`, `leads_findNone`: without checkpoints, one function
    allows every block, and the other one finds no block.
  * `checkpoints_none`: a chain without checkpoints has the properties that the
    header checks need.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Given NodeAt flagWord)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The interface value with the words `t` and `o` is nil, or it holds a node at
the height `c`. -/
def FoundAt (G : Program) (S : Given) (t o : Word) : Option Nat → Prop
  | none => t = 0#64
  | some n => t = nodeTable ∧ ∃ h, NodeAt G.base S o h n

/-- What the header checks need from the checkpoints of the chain at `a`. A
block with the hash `h` may stand at the height `n` if `good n h`. The latest
checkpoint that the chain has reached is at one of the heights `last`. The
object remembers it in two words, which have the values `u` and `v`. -/
structure Checkpoints (G : Program) (S : Given) (a u v : Word) (good : Nat → Hash256 → Bool)
    (last : Option Nat → Prop) : Prop where
  /-- The program may write the two words. -/
  own : Owned (reads G.p) (writes G.p) 8 (a + 240#64, 16)
  /-- `VerifyCheckpoint` gets a height and points to a hash. -/
  verify : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word) (n : Nat) (h : Hash256),
    Linked G.p BtcdCheckpointAMD64.image m →
    Ready G S r m [(r 4 + 8#64, 24)] [(r 1, 32)] (G.deep + 496) (4 * G.fee) →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24) → Shown (reads G.p) 1 (r 1, 32) →
    r 0 = a → r 3 = BitVec.ofNat 64 n → n < 2 ^ 31 → Symbolic.Bytes m (r 1) h.bytes →
    Leads G.p G.lib ⟨btcdAMD64VerifyCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64VerifyCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (4 * G.fee)
        fun q _ => BitVec.setWidth 8 (q 0) = if good n h then 1#8 else 0#8)
  /-- `FindPreviousCheckpoint` returns the block of a checkpoint and no error. -/
  find : ∀ (r : Nat → Word) (f : Flags) (m : Memory) (fs : Word),
    Linked G.p BtcdCheckpointAMD64.image m →
    Ready G S r m [(r 4 + 8#64, 8), (a + 240#64, 16)] [] (G.deep + 496) (4 * G.fee) →
    Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 8) → r 0 = a →
    readLE m (a + 240#64) 8 = u → readLE m (a + 248#64) 8 = v →
    Leads G.p G.lib ⟨btcdAMD64FindCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64FindCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (a + 240#64, 16)]
        (4 * G.fee) fun q _ => q 1 = 0#64 ∧ ∃ c, last c ∧ FoundAt G S (q 0) (q 3) c)

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {a u v : Word}
  {f g : Flags} {fs : Word}

set_option maxRecDepth 65536 in
/-- Without checkpoints, the inner function allows every block. -/
private theorem leads_matchNone (code : Linked G.p BtcdCheckpointAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [] (0 + 80) 0)
    (shown : Shown (reads G.p) 8 (r 0 + 8#64, 8)) (own : Within S.I (r 0 + 8#64, 8))
    (none : readLE S.start (r 0 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64MatchCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64MatchCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] 0 fun q _ =>
        BitVec.setWidth 8 (q 0) = 1#8) := by
  xgo_start 72
  xgo_run
  xgo_return
  rfl

set_option maxRecDepth 65536 in
/-- Without checkpoints, the inner function finds none. -/
private theorem leads_searchNone (code : Linked G.p BtcdCheckpointAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8)] [] (0 + 120) 0)
    (shown : Shown (reads G.p) 8 (r 0 + 8#64, 8)) (own : Within S.I (r 0 + 8#64, 8))
    (none : readLE S.start (r 0 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64SearchCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64SearchCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 8)] 0 fun q _ =>
        q 0 = 0#64 ∧ q 3 = 0#64 ∧ q 1 = 0#64) := by
  xgo_start 112
  xgo_run
  xgo_return
  exact ⟨trivial, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- Without checkpoints, every block is valid. -/
theorem leads_verifyNone (code : Linked G.p BtcdCheckpointAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 24)] [(r 1, 32)] (G.deep + 496) (4 * G.fee))
    (shown : Shown (reads G.p) 8 (r 0 + 8#64, 8)) (own : Within S.I (r 0 + 8#64, 8))
    (none : readLE S.start (r 0 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64VerifyCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64VerifyCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 24)] (4 * G.fee)
        fun q _ => BitVec.setWidth 8 (q 0) = 1#8) := by
  xgo_start 32
  xgo_run
  xgo_call leads_matchNone with q heap one
  xgo_run
  xgo_return
  exact one

set_option maxRecDepth 65536 in
/-- Without checkpoints, the chain has reached none. -/
theorem leads_findNone (code : Linked G.p BtcdCheckpointAMD64.image m)
    (ready : Ready G S r m [(r 4 + 8#64, 8), (r 0 + 240#64, 16)] [] (G.deep + 496) (4 * G.fee))
    (shown : Shown (reads G.p) 8 (r 0 + 8#64, 8)) (own : Within S.I (r 0 + 8#64, 8))
    (none : readLE S.start (r 0 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdAMD64FindCheckpointBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64FindCheckpointBase, r, f, m, fs⟩ [(r 4 + 8#64, 8), (r 0 + 240#64, 16)]
        (4 * G.fee) fun q _ => q 0 = 0#64 ∧ q 1 = 0#64) := by
  xgo_start 16
  xgo_run
  xgo_call leads_searchNone with q heap ⟨one, two, three⟩
  xgo_run
  xgo_return
  exact ⟨trivial, trivial⟩

/-- A chain without checkpoints allows every block. The word at 8 has the number
of the checkpoints. -/
theorem checkpoints_none (shown : Shown (reads G.p) 8 (a + 8#64, 8))
    (own : Within S.I (a + 8#64, 8)) (none : readLE S.start (a + 8#64) 8 = 0#64)
    (words : Owned (reads G.p) (writes G.p) 8 (a + 240#64, 16)) :
    Checkpoints G S a u v (fun _ _ => true) (· = .none) where
  own := words
  verify r f m fs n h code ready _ _ at_ _ _ _ := by
    subst at_
    exact leads_verifyNone code ready shown own none
  find r f m fs code ready _ at_ _ _ := by
    subst at_
    exact (leads_findNone code ready shown own none).mono fun t back =>
      { back with out := ⟨back.out.2, .none, rfl, back.out.1⟩ }

end BtcLean.Impl.ISA.X86.Chain
