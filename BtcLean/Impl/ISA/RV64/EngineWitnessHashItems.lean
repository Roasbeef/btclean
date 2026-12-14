import BtcLean.Impl.ISA.RV64.EngineWitnessHashStep

/-!
  # The original RV64 operands and computed hash across later pushes

  The digest lives in a separate allocation. Preserving the original
  script reads does not by itself preserve those twenty bytes.

  Checked claims:
  * The next opcode index store leaves the digest bytes intact.
  * Step's frame, the tokenizer and the fourth slot miss the digest.
  * The bottom three slots therefore retain both headers and contents.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {u back : State}

open BtcLean.Impl.ISA.Scan (Framed)

variable {t w : State}

variable {v s out : State}

variable {heap : Memory} {n : Nat}

open BtcLean.Impl.ISA.Core.Copy (Prefix)

variable {a b c q z : State} {x : Word}


/-- All twenty bytes at the allocation equal HASH160 of the second
unlocking item. -/
def DigestAt (heap : Memory) (key : Script.Token) : Prop :=
  ∀ j (hj : j < (Hash160.hash160 key.data).length),
    heap (window 4 + word j) = (Hash160.hash160 key.data)[j].toBitVec

/-- The three operands below the expected locking hash. -/
structure HashItems (m heap : Memory) (sig : List UInt8) (signature key : Script.Token) :
    Prop where
  /-- The first item is the original signature. -/
  first : PushItem permissions live m old (window 2) 0xc000 0 0 sig.length signature heap
  /-- The second item is the original key. -/
  second : PushItem permissions live m old (window 2) 0xc000 1
    signature.byteSize sig.length key heap
  /-- The third slot addresses exactly twenty bytes. -/
  third : SliceAt heap (StackPush.slot (window 2) 2) (window 4) 20 20
  /-- Its backing object still holds the computed digest. -/
  digest : DigestAt heap key

/-- After publication all three live items have these views. -/
theorem PublishedStack.items (stack : PublishedStack m heap sig signature key) :
    HashItems m heap sig signature key :=
  ⟨stack.first, stack.second, stack.top, stack.digest⟩

/-- The three views carry over when the live reads,
prior headers and all digest bytes survive. -/
theorem HashItems.keep {next : Memory} (items : HashItems m heap sig signature key)
    (kept : Core.Heap.Preserved live old 296 m next)
    (prev : PriorSlots (window 2) 3 heap next) (digest : DigestAt next key) :
    HashItems m next sig signature key := by
  refine ⟨items.first.keep prev (by decide) kept, items.second.keep prev (by decide) kept,
    ?_, digest⟩
  simp (disch := decide) only [SliceAt, prev 2 (by decide)]
  exact items.third

/-- The opcode index store leaves the allocated digest intact. -/
theorem DigestAt.advance (held : DigestAt m key) (next : Word) :
    DigestAt (storeLE 8 m (window 0 + 160) next) key := by
  have frame : Framed m (storeLE 8 m (window 0 + 160) next) (window 0 + 160) 8 :=
    fun _ _ gap => gap.read_store _ _
  intro j hj
  have bound := hj.trans_le (Hash160.hash160_length _).le
  exact (frame.byte (separate (by decide) (by decide) (by decide)) bound).trans (held j hj)

/-- The tokenizer writes, spills, depth change and fourth slot
publication all miss the allocated twenty-byte digest. -/
theorem DigestAt.push (held : DigestAt m key)
    (effects : ReadEffects m heap (base old) (window 0))
    (done : AfterPush heap (dispatchBase old) (window 0) (window 2) 0x6000
      0x9000 3 1003 2 25 ⟨20, h⟩ t) : DigestAt t.mem key := by
  intro j hj
  have bound := hj.trans_le (Hash160.hash160_length _).le
  have outside {x : Word} {n : Nat} (lo : x.toNat + n ≤ (window 4).toNat) :
      DisjointRead x n (window 4 + word j) 1 :=
    (separate (lo.trans (by decide)) (by decide : (window 4).toNat + 20 ≤ 2 ^ 64)
      (.inl lo)).field j 1 bound
  obtain ⟨_, _, _, _, _, mem, _⟩ := done
  have same : readLE t.mem (window 4 + word j) 1 = readLE m (window 4 + word j) 1 := by
    rw [mem]
    exact (afterPayload_read (outside (by decide)) (outside (by decide)) (outside (by decide))
      _ _ _ _).trans (effects.keep (outside (by decide)) (outside (by decide))
      (outside (by decide)))
  rw [readByte, readByte] at same
  refine Eq.trans ?_ (held j hj)
  simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
