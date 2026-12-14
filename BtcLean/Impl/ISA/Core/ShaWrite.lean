import BtcLean.Impl.ISA.Core.ShaBuffer
import BtcLean.Impl.ISA.ShaReply

/-!
  # Core's first SHA-256 Write service

  A single Write starts on the actual initialized receiver. This
  models its effect on the SHA object. The caller checks the ABI,
  permissions, source separation and scratch separately.

  Checked claims:
  * The service reads the represented bytes at the incoming pointer.
  * Only full blocks are compressed and the suffix remains buffered.
  * Every disjoint read survives the response.
-/

namespace BtcLean.Impl.ISA.Core.Sha

open BtcLean.Impl.Btcd.RiscV
open Tokenizer (word)
open Scan (Framed)
open BtcLean.Sha256

variable {m heap : Memory} {ctx src len dest base : Word} {bytes : List UInt8} {n : Nat}

/-- Model the first Write. The receiver supplies the current chaining
words and the input pointer and length select every message byte. -/
def write (m : Memory) (ctx src len : Word) : Memory :=
  let data := ShaReply.argument m src len
  let tail := pending data
  let blocks := rounds (chaining m ctx) (complete data)
  save (storeLE 8 (install m (ctx + 32) tail) (ctx + 96) len) ctx blocks

/-- The service modifies only the receiver. -/
theorem writeFramed (m : Memory) (ctx src len : Word) :
    Framed m (write m ctx src len) ctx 104 := by
  intro a n gap
  have kept : DisjointRead ctx 32 a n := by simpa using gap.storeField 0 32 (by decide)
  have fit : 32 + (pending (ShaReply.argument m src len)).length ≤ 104 := by
    rw [pending_length]
    omega
  unfold write
  exact (saveFramed _ _ _ _ _ kept).trans (((gap.storeField 96 8 (by decide)).read_store
    _ _).trans (installFramed _ _ _ _ _ (gap.storeField 32 _ fit)))

/-- Write on an initialized receiver compresses the selected full
blocks and stores the remaining suffix and the total byte count. -/
theorem written (init : Initial m ctx) (lenEq : len = word bytes.length)
    (bound : bytes.length < 2 ^ 64)
    (input : ∀ i (hi : i < bytes.length), m (src + word i) = bytes[i].toBitVec) :
    Buffered (write m ctx src len) ctx bytes := by
  have short : (pending bytes).length < 64 := by
    rw [pending_length]
    exact Nat.mod_lt _ (by decide)
  let heap := install m (ctx + 32) (pending bytes)
  let out := storeLE 8 heap (ctx + 96) len
  let state := rounds initialHash (complete bytes)
  have effect : write m ctx src len = save out ctx state := by
    simp only [write, ShaReply.reads lenEq bound input, init.words, out, heap, state]
  rw [effect]
  have stateSize : state.size = 8 := sizeRounds (by rfl) _
  have unchanged := saveFramed out ctx state
  have apart : DisjointRead ctx 32 (ctx + 96) 8 := by
    simpa using DisjointRead.atOffsets ctx
      (dst := 0) (src := 96) (width := 32) (count := 8) (by decide)
  refine ⟨chaining_save out ctx stateSize, ?_, bound, ?_⟩
  · exact (unchanged _ _ apart).trans ((Scan.read_eight ..).trans lenEq)
  intro i hi
  have first : DisjointRead ctx 32 (ctx + 32) 64 := by
    simpa using DisjointRead.atOffsets ctx
      (dst := 0) (src := 32) (width := 32) (count := 64) (by decide)
  have last : DisjointRead (ctx + 96) 8 (ctx + 32) 64 :=
    DisjointRead.atOffsets ctx (by decide)
  have kept : Framed heap out (ctx + 96) 8 := fun _ _ gap => gap.read_store _ _
  have lt := hi.trans short
  exact (unchanged.byte first lt).trans ((kept.byte last lt).trans
    (installed _ _ (by omega) i hi))

end BtcLean.Impl.ISA.Core.Sha
