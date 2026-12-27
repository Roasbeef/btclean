import BtcLean.Consensus.BlockMerkle
import BtcLean.Impl.ISA.RV64.Chain.BlockLeaves
import BtcLean.Impl.ISA.RV64.Chain.Texts
import BtcLean.Impl.ISA.RV64.Chain.TextLength

/-!
  # The frame of CheckMerkleRoot in Core on RV64

  `CheckMerkleRoot` compares the merkle root of the transactions with the root
  in the header. A block object remembers with a flag that it has passed the
  check. The function either sets the flag and returns true, or it records a
  rejection in the state and returns false.

  Checked claims:
  * `Finished.since`: the effect of `BlockMerkleRoot` in terms of `Since`.
  * `rootEqual_iff`: the comparison of the 32 bytes decides equality of the
    roots.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean BtcLean.Impl.BitcoinCore
open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSpend (Data)
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {m mid heap : Memory}
  {r u : Nat → Word} {cell a c d : Word} {n : Nat}

/-- The transactions survive changes of writable bytes. -/
theorem TxsAt.frozen {xs : List Tx} (h : TxsAt p a xs m) (keep : Frozen p m heap) :
    TxsAt p a xs heap := VectorAt.frozen h keep

/-- A flag of an object. If it is set then `P` holds. -/
structure Flag (p : Permissions) (H : Heap (Data p)) (a : Word) (P : Prop) (m : Memory) : Prop where
  /-- The program may use the byte. -/
  own : Owned p.readable p.writable 1 (a, 1)
  /-- The byte is in use. -/
  taken : H.Owned m a 1
  /-- The meaning. -/
  value : readLE m a 1 ≠ 0#64 → P

/-- The functions that the check calls. -/
structure CheckCover (p : Permissions) (lib : Library) (H : Heap (Data p)) : Prop extends
    RootCover p lib H where
  /-- `strlen`. -/
  texts : lib.Covers (textLibrary p)

/-- What the caller of the check provides. A0 is the block and A1 the state. -/
structure RootCheckSite (p : Permissions) (H : Heap (Data p)) (b : BtcLean.Block) (r : Nat → Word)
    (m : Memory) : Prop where
  /-- The return address is even. -/
  link : (r 1).toNat % 2 = 0
  /-- The stack of the function and of the functions that it calls. -/
  stack : Owned p.readable p.writable 16 (r 2 - 4624#64, 4624)
  /-- The stack is in use. -/
  stackTaken : H.Owned m (r 2 - 4624#64) 4624
  /-- The header of the block. -/
  header : HeaderAt p (r 10) b.header m
  /-- The transactions of the block. -/
  txs : TxsAt p (r 10 + 80#64) b.txs.val m
  /-- The flag of the block. -/
  flag : Flag p H (r 10 + 106#64) b.MerkleChecked m
  /-- The flag is not on the stack. -/
  flagGap : Apart (r 2 - 4624#64, 4624) (r 10 + 106#64, 1)
  /-- The state has no verdict yet. -/
  state : FreshState p H (r 11) m
  /-- The state is not on the stack. -/
  stateGap : Apart (r 2 - 4624#64, 4624) (r 11, 72)
  /-- The texts of the rejections. -/
  texts : Constant p coreRV64RootTextsBase coreRV64RootTexts m
  /-- The number of transactions is not too large. -/
  small : 64 * b.txs.val.length ≤ largeLimit

/-- The number of requests of `BlockMerkleRoot`. -/
def rootCost (n : Nat) : Nat := units (64 * n) + units (32 * n)

/-- The effect of `BlockMerkleRoot`. -/
theorem Finished.since {s : Word × Nat} {R F : Word} {xs : List Hash256}
    (h : Finished H s R F n xs m heap) :
    Since H [] [(R, 32), (F, 1), s] (rootCost n) m heap := by
  refine ⟨h.keeps.parts ?_, fun x own _ => h.used x own,
    fun a k pos nonzero live _ => h.blocks a k pos nonzero live, fun k all => h.room k ?_⟩
  · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, forall_eq_or_imp, forall_eq]
    refine ⟨.inl .refl, .inr (.inl ?_), .inr (.inr .refl)⟩
    unfold flagSize
    split
    · exact fun x hit => absurd hit (Nat.not_lt_zero _)
    · exact .refl
  · rwa [rootCost, Nat.add_comm (units _), ← Nat.add_assoc, Nat.add_right_comm] at all

/-- The comparison of the bytes decides equality. -/
theorem rootEqual_iff {x y : Hash256} (one : Spells c x.bytes m) (two : Spells d y.bytes m) :
    Copy m m c d 32 ↔ x = y := by
  have size (z : Hash256) : z.bytes.length = 32 := by rw [Hash256.bytes, Hash256.length_val]
  refine ⟨fun same => ?_, ?_⟩
  · refine Subtype.ext (List.ext_getElem ((size x).trans (size y).symm) fun i lt lt' => ?_)
    have same : m (d + word i) = m (c + word i) := (same i (size x ▸ lt)).symm
    rw [one i lt, two i lt'] at same
    exact (UInt8.toBitVec_inj.mp same).symm
  · rintro rfl i lt
    have lt : i < x.bytes.length := (size x).symm ▸ lt
    exact (one i lt).trans (two i lt).symm

/-- The memory of the function's frame. -/
structure RootCheckSaved (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code. -/
  code : Linked p CoreBlockRV64.image heap
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 56#64) 8 = readLE heap cell 8

/-- The frame survives a call that keeps its bytes. -/
theorem RootCheckSaved.copied (h : RootCheckSaved p lib cell r mid) (host : Host p lib cell heap)
    (code : Linked p CoreBlockRV64.image heap)
    (frame : Copy mid heap (r 2 - 56#64) (r 2 - 56#64) 56)
    (guard : Copy mid heap cell cell 8) : RootCheckSaved p lib cell r heap := by
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, sg⟩ := h
  constructor <;> rv_fact

set_option maxRecDepth 65536 in
/-- The function returns the value of register 19. -/
theorem rootExit {v : Word} {post : State → Prop}
    (stack : Owned p.readable p.writable 16 (r 2 - 4624#64, 4624))
    (saved : RootCheckSaved p lib cell r heap) (u2 : u 2 = r 2 - 160#64) (u19 : u 19 = v)
    (u20 : u 20 = cell) (kept : Keeps [3, 4, 21, 22, 23, 24, 25, 26, 27] u r)
    (next : ∀ q, q 10 = v → q 2 = r 2 → Keeps CoreSha.saved q r →
      Leads p lib ⟨r 1 &&& 18446744073709551614#64, q, heap⟩ post) :
    Leads p lib ⟨coreRV64CheckMerkleRootBase + 40#64, u, heap⟩ post := by
  have code' := saved.code .checkMerkleRoot
  have host := saved.host
  obtain ⟨slot, slotFixed, slotValue, guard, guardFixed, keep, bytes⟩ := host
  obtain ⟨_, _, s1, s8, s9, s18, s19, s20, sg⟩ := saved
  rv_run code'
  rv_run code'
  refine next _ ?_ ?_ ?_
  · rv_fact
  · rv_fact
  · rv_keeps

end BtcLean.Impl.ISA.RV64.Chain
