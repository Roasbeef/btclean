import SailExecuteKeyHashText

/-!
  # The charged OP_HASH160 call saves the duplicated key

  The linked opcode pops the third element through nipN, saves its
  slice header, and requests storage for the digest. Reads use only
  the low stack and the bounded ordinary heap windows.

  Checked claims:
  * The exact reached state and dispatch data lead through the
    checked nipN return to the linked allocation request.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open EngineWitness (old)
open PushFixture (ram ordinary below)
open Execute (HashRequest hashBase)
open EngineWitness.KeyHash (hashFrame separateHash)
open Tokenizer (sliceCapacity sliceBase)

set_option maxRecDepth 65536

variable {m : Memory} {i count : Nat} {sig pk h : List UInt8}
  {signature key : Script.Token} {s t u w : State}

/-- During the pop and its return only the four certified intervals
of this segment can supply a fetched instruction. -/
abbrev hashPolicy : Permissions := withinImages ram HashImages

/-- The two heap bounds place a complete read in ordinary RAM. -/
theorem heapRead {a : Word} {n : Nat}
    (lo : 0x4000000 ≤ a.toNat) (hi : a.toNat + n ≤ 0x4070000) :
    Span ram.readable a n :=
  EngineWitness.interval (by omega)
    (fun _ left right => .inr ⟨lo.trans left, right.trans_le hi⟩)

/-- The checked handler consumes the exact duplicate left by OP_DUP
and saves its pointer, length and capacity before the allocation. -/
theorem Paired.request (run : Paired m i sig h signature key s)
    (loaded : Loaded ram HashImages s.mem)
    (guard : readLE m (0x6000 + 16) 8 = 0x7000) :
    ∃ w, HashRequest hashPolicy (hashBase old) (EngineWitness.window 0) 0x6000
      (sliceBase 0xc000 signature.byteSize sig.length key.opcode)
      (word key.data.length) (sliceCapacity signature.byteSize sig.length key.opcode) 2 s w := by
  obtain ⟨_, _, _, _, checked, _⟩ := run
  obtain ⟨_, _, copy, _⟩ := checked.items
  have post := checked.2.2
  obtain ⟨ex, image, _⟩ := loaded _ _ .handler
  obtain ⟨nx, nip, _⟩ := loaded _ _ .nip
  obtain ⟨jx, jump, _⟩ := loaded _ _ .jump
  have room : (readLE s.mem (0x6000 + 16) 8).toNat < (hashBase old + 128).toNat := by
    rw [post.kept _ _ (EngineWitness.low (by decide))
      (EngineWitness.separate (by decide) (by decide) (by decide)), guard]
    decide
  have update : DataAccess ram.writable (EngineWitness.window 0 + 288 + 8) 8 := by
    refine ⟨by decide, EngineWitness.interval (by decide) ?_⟩
    intro x start stop
    exact .inr ⟨le_trans (by decide) start, stop.trans_le (by decide)⟩
  have safe : DisjointRead (hashBase old) 296 btcdRV64OpcodeHash160Base
      btcdRV64OpcodeHash160.size :=
    EngineWitness.separate (by decide) ex.2.1 (.inl (by decide))
  have pop := Execute.hashPop (p := hashPolicy) (d := 2) (g := 0x6000) (sp := hashBase old)
    (main := EngineWitness.window 2) (by decide) post.call image (member_access .handler ex) safe
    nip (member_access .nip nx) (EngineWitness.separate (by decide) nx.2.1 (.inl (by decide)))
    hashFrame.1 hashFrame.2 ⟨by decide, below (by decide)⟩
    ⟨by decide, below (by decide)⟩
    (EngineWitness.separate (by decide) (by decide) (by decide)) room
    ⟨by decide, heapRead (by decide) (by decide)⟩ (heapRead (by decide) (by decide))
    (by decide) update (heapRead (by decide) (by decide)) (by decide)
    (separateHash.field 288 24 (by decide))
    (EngineWitness.separate (by decide) (by decide) (by decide)) post.header copy.1
  exact Execute.hashRequest image (member_access .handler ex) safe jump (member_access .jump jx)
    (EngineWitness.separate (by decide) jx.2.1 (.inl (by decide))) hashFrame.1 hashFrame.2 pop

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.heapRead
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture.Paired.request

end BtcLean.Impl.ISA.RV64.SailCheck.KeyFixture
