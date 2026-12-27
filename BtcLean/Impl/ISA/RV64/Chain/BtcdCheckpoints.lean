import BtcLean.Impl.ISA.BlockImages.BtcdCheckpointRV64
import BtcLean.Impl.ISA.RV64.Chain.Go.ChainAt
import BtcLean.Impl.ISA.RV64.Chain.Go.ParamsAt
import BtcLean.Impl.ISA.RV64.Chain.Go.Tactic

/-!
  # The checkpoints of a BlockChain in btcd on RV64

  A checkpoint fixes the hash of the block at some height. This is a policy of
  the node and no rule of the consensus. A chain may have no checkpoints.

  Checked claims:
  * `leads_verifyNone`, `leads_searchNone`, `leads_findNone`: without
    checkpoints, one function allows every block, and the others find no block.
  * `checkpoints_none`: a chain without checkpoints has the properties that the
    header checks need.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide Go

/-- The interface value with the words `t` and `o` is nil, or it holds a node at
the height `c`. -/
def FoundAt (G : Program) (S : Given) (t o : Word) : Option Nat → Prop
  | none => t = 0#64
  | some n => t = nodeTable ∧ ∃ h, NodeAt G S o h n

/-- What the header checks need from the checkpoints of the chain at `a`. A
block with the hash `h` may stand at the height `n` if `good n h`. The latest
checkpoint that the chain has reached is at one of the heights `last`. The
object remembers it in two words, which have the values `u` and `v`. -/
structure Checkpoints (G : Program) (S : Given) (a u v : Word) (good : Nat → Hash256 → Bool)
    (last : Option Nat → Prop) : Prop where
  /-- The program may write the two words. -/
  own : Owned G.p.readable G.p.writable 8 (a + 240#64, 16)
  /-- `VerifyCheckpoint` gets a height and points to a hash. -/
  verify : ∀ (r : Nat → Word) (m : Memory) (n : Nat) (h : Hash256),
    Linked G.p BtcdCheckpointRV64.image m →
    Ready G S r m [(r 2 + 8#64, 24)] [(r 12, 32)] (G.deep + 496) (4 * G.fee) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 24) → Shown G.p.readable 1 (r 12, 32) →
    r 10 = a → r 11 = BitVec.ofNat 64 n → n < 2 ^ 31 → Symbolic.Bytes m (r 12) h.bytes →
    Leads G.p G.lib ⟨btcdRV64VerifyCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64VerifyCheckpointBase, r, m⟩ [(r 2 + 8#64, 24)] (4 * G.fee) fun q _ =>
        q 10 = flagWord (good n h))
  /-- `FindPreviousCheckpoint` returns the block of a checkpoint and no error. -/
  find : ∀ (r : Nat → Word) (m : Memory), Linked G.p BtcdCheckpointRV64.image m →
    Ready G S r m [(r 2 + 8#64, 8), (a + 240#64, 16)] [] (G.deep + 496) (4 * G.fee) →
    Owned G.p.readable G.p.writable 8 (r 2 + 8#64, 8) → r 10 = a →
    readLE m (a + 240#64) 8 = u → readLE m (a + 248#64) 8 = v →
    Leads G.p G.lib ⟨btcdRV64FindCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64FindCheckpointBase, r, m⟩ [(r 2 + 8#64, 8), (a + 240#64, 16)]
        (4 * G.fee) fun q _ => q 12 = 0#64 ∧ ∃ c, last c ∧ FoundAt G S (q 10) (q 11) c)

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {a u v : Word}

set_option maxRecDepth 65536 in
/-- Without checkpoints, the inner function allows every block. -/
private theorem leads_matchNone (code : Linked G.p BtcdCheckpointRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [] (0 + 72) 0)
    (shown : Shown G.p.readable 8 (r 10 + 8#64, 8)) (own : Within S.I (r 10 + 8#64, 8))
    (none : readLE S.start (r 10 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64MatchCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64MatchCheckpointBase, r, m⟩ [(r 2 + 8#64, 24)] 0 fun q _ =>
        q 10 = 1#64) := by
  go_start 72
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- Without checkpoints, the inner function finds none. -/
theorem leads_searchNone (code : Linked G.p BtcdCheckpointRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8)] [] (0 + 112) 0)
    (shown : Shown G.p.readable 8 (r 10 + 8#64, 8)) (own : Within S.I (r 10 + 8#64, 8))
    (none : readLE S.start (r 10 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64SearchCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64SearchCheckpointBase, r, m⟩ [(r 2 + 8#64, 8)] 0 fun q _ =>
        q 10 = 0#64 ∧ q 11 = 0#64 ∧ q 12 = 0#64) := by
  go_start 112
  go_run
  go_return
  exact ⟨trivial, trivial, trivial⟩

set_option maxRecDepth 65536 in
/-- Without checkpoints, every block is valid. -/
theorem leads_verifyNone (code : Linked G.p BtcdCheckpointRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 24)] [(r 12, 32)] (G.deep + 496) (4 * G.fee))
    (shown : Shown G.p.readable 8 (r 10 + 8#64, 8)) (own : Within S.I (r 10 + 8#64, 8))
    (none : readLE S.start (r 10 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64VerifyCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64VerifyCheckpointBase, r, m⟩ [(r 2 + 8#64, 24)] (4 * G.fee) fun q _ =>
        q 10 = 1#64) := by
  go_start 32
  go_run
  go_call leads_matchNone with q heap one
  go_run
  go_return

set_option maxRecDepth 65536 in
/-- Without checkpoints, the chain has reached none. -/
theorem leads_findNone (code : Linked G.p BtcdCheckpointRV64.image m)
    (ready : Ready G S r m [(r 2 + 8#64, 8), (r 10 + 240#64, 16)] [] (G.deep + 496) (4 * G.fee))
    (shown : Shown G.p.readable 8 (r 10 + 8#64, 8)) (own : Within S.I (r 10 + 8#64, 8))
    (none : readLE S.start (r 10 + 8#64) 8 = 0#64) :
    Leads G.p G.lib ⟨btcdRV64FindCheckpointBase, r, m⟩
      (Returned G ⟨btcdRV64FindCheckpointBase, r, m⟩ [(r 2 + 8#64, 8), (r 10 + 240#64, 16)]
        (4 * G.fee) fun q _ => q 10 = 0#64 ∧ q 12 = 0#64) := by
  go_start 16
  go_run
  go_call leads_searchNone with q heap ⟨one, two, three⟩
  go_run
  go_return
  exact ⟨trivial, trivial⟩

/-- A chain without checkpoints allows every block. The word at 8 has the number
of the checkpoints. -/
theorem checkpoints_none (shown : Shown G.p.readable 8 (a + 8#64, 8))
    (own : Within S.I (a + 8#64, 8)) (none : readLE S.start (a + 8#64) 8 = 0#64)
    (words : Owned G.p.readable G.p.writable 8 (a + 240#64, 16)) :
    Checkpoints G S a u v (fun _ _ => true) (· = .none) where
  own := words
  verify r m n h code ready _ _ at_ _ _ _ := by
    subst at_
    exact leads_verifyNone code ready shown own none
  find r m code ready _ at_ _ _ := by
    subst at_
    exact (leads_findNone code ready shown own none).mono fun t back =>
      { back with out := ⟨back.out.2, .none, rfl, back.out.1⟩ }

end BtcLean.Impl.ISA.RV64.Chain
