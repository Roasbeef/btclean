import BtcLean.Impl.ISA.RV64.Chain.Go.CopyWords
import BtcLean.Impl.ISA.X86.Chain.BtcdLinkNode
import BtcLean.Impl.ISA.X86.Chain.BtcdCalcWork
import BtcLean.Impl.ISA.X86.Chain.Go.HashLibrary
import BtcLean.Impl.ISA.Symbolic.ByteStrings

/-!
  # btcd's initBlockNode on x86-64

  btcd keeps one node for each block that it knows. initBlockNode fills in a
  new one: the hash and the fields of the header, the height, the pointers to
  the parent and to an older ancestor, and the total work of the chain.

  Checked claims:
  * `leads_initNode`: for each header and each valid chain of parents, the
    object is the node of the new block on top of that chain. In particular the
    total work is the sum of the work of all blocks.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64.Go (Big ChainAt Given NewNode NodeWords copy_words epoch)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Consensus.Pow
open BtcLean.Impl.ISA.RV64.Chain
open Wide Go

variable {G : Program} {S : Given} {r : Nat → Word} {m : Memory} {h : BlockHeader}
  {f g : Flags} {fs : Word}
  {l : List BlockHeader}

private theorem unix_word (n : Nat) :
    18446744011573954816#64 + BitVec.ofNat 64 (n + epoch) = BitVec.ofNat 64 n := by
  rw [Nat.add_comm, BitVec.ofNat_add, ← BitVec.add_assoc,
    show 18446744011573954816#64 + BitVec.ofNat 64 epoch = 0#64 from rfl, BitVec.zero_add]

private theorem word_word (x : UInt32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.ofNat 64 x.toNat)) >>> 0)) = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ushiftRight_zero, narrow_wide, narrow_ofNat, wide_small x.toNat_lt]

set_option maxRecDepth 65536 in
/-- initBlockNode makes the node of a new block. The object at RAX has zeros
or old data, RBX points to the header and RCX to the node of the parent. -/
theorem leads_initNode (rt : Runtime G) (big : BigLibrary G) (math : BigArithmetic G)
    (hashes : HashLibrary G)
    (work : Linked G.p BtcdWorkAMD64.image m) (code : Linked G.p BtcdHeaderAMD64.image m)
    (types : BtcdTypes S) (globals : BtcdGlobals G S)
    (ready : Ready G S r m [(r 4 + 8#64, 24), (r 0, 120)] [] (G.deep + 128 + 80 + 256)
      (10 * G.fee))
    (spill : Owned (reads G.p) (writes G.p) 8 (r 4 + 8#64, 24))
    (obj : Owned (reads G.p) (writes G.p) 8 (r 0, 120))
    (head : HeaderAt G S (r 3) h) (parent : ChainAt G.base S (r 1) l) 
    (low : l.length + 1 < 2 ^ 31) :
    Leads G.p G.lib ⟨btcdAMD64InitNodeBase, r, f, m, fs⟩
      (Returned G ⟨btcdAMD64InitNodeBase, r, f, m, fs⟩ [(r 4 + 8#64, 24), (r 0, 120)] (10 * G.fee)
        fun _ heap => NewNode G.base S m heap (r 0) (r 1) l h) := by
  have flag := rt.flag
  have shown : Shown (reads G.p) _ _ := head.shown
  have own := head.own
  have nanos := head.nanos
  have seconds := head.time
  have bits := head.bits
  have version := head.version
  have nonce := head.nonce
  have type : Within S.I (0xa845e0#64, 48) := types.blockNode.own
  have size : readLE S.start 0xa845e0#64 8 = 120#64 := types.blockNode.read 0 8 120 (by decide)
  xgo_start 248
  xgo_run
  xgo_call hashes.headerHash _ _ _ _ _ h with q heap hash₀
  xgo_run
  xgo_call leads_calcWork rt big math work types globals with q heap
    ⟨d, len, cap, fresh, fresh', sum, slice, apart, value, few⟩
  rw [narrow_ofNat, wide_small h.bits.toNat_lt, bitsOf_ofNat] at value
  xgo_run 368
  refine leads_have (fun heap =>
      NodeWords heap (r 4 + 18446744073709551472#64) 0#64 0#64 (q 0) 0 h ∧
      Big heap (q 0) d len cap (blockProof h.bits)) ⟨?_, value.same (by region) (by region)⟩
    fun ⟨node, value⟩ => ?_
  · have root : Symbolic.Bytes S.start (r 3 + 36#64) h.merkleRoot.bytes := head.root.value
    clear * - hash₀ root now
    constructor
    all_goals try simp only [readMemory, BitVec.add_assoc, addLiterals]
    · refine fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
        (hash₀ i lt)
      interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    · rfl
    · exact word_word h.version
    · exact word_word h.bits
    · exact word_word h.nonce
    · rw [BitVec.add_comm]
      exact unix_word _
    · refine fun i lt => (copy_words (n := 4) (fun k less => ?_) i (by simpa using lt)).trans
        (root i lt)
      interval_cases k <;> simp only [Nat.mul_zero, Nat.reduceMul, readMemory, BitVec.add_zero,
        BitVec.add_assoc, addLiterals]
    · rfl
  xgo_run
  refine leads_branch (fun off => ?_) fun on => ?_
  · xgo_run 485
    refine leads_have (fun heap => NodeWords heap (r 0) 0#64 0#64 (q 0) 0 h ∧
        Big heap (q 0) d len cap (blockProof h.bits))
      ⟨node.copy (copy_words (n := 15) fun k lt => ?_), value.same (by region) (by region)⟩
      fun ⟨node, value⟩ => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    xgo_meet 0x7a2385 [3 ↦ r 0] with u heap
    refine leads_linkNode rt math code ready ?_ ?_ spill obj sum slice ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ (node.same (by region)) (value.same (by region) (by region)) few parent low
    · xgo_midway
    · go_state
    all_goals first
      | with_reducible assumption
      | region
      | simp only [readMemory]
  · xgo_run
    xgo_call rt.barrierMove _ _ _ _ _ 120 with u heap ⟨⟩
    replace node := node.same (heap := heap) (by region)
    replace value := value.same (heap := heap) (by region) (by region)
    xgo_run 485
    refine leads_have (fun heap => NodeWords heap (r 0) 0#64 0#64 (q 0) 0 h ∧
        Big heap (q 0) d len cap (blockProof h.bits))
      ⟨node.copy (copy_words (n := 15) fun k lt => ?_), value.same (by region) (by region)⟩
      fun ⟨node, value⟩ => ?_
    · interval_cases k
      all_goals simp only [readMemory, Nat.reduceMul, BitVec.add_assoc, addLiterals,
        BitVec.add_zero]
    xgo_meet 0x7a2385 [3 ↦ r 0] with u heap
    refine leads_linkNode rt math code ready ?_ ?_ spill obj sum slice ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ (node.same (by region)) (value.same (by region) (by region)) few parent low
    · xgo_midway
    · go_state
    all_goals first
      | with_reducible assumption
      | region
      | simp only [readMemory]

end BtcLean.Impl.ISA.X86.Chain
