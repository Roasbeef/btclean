import BtcLean.Impl.ISA.RV64.ExecuteVerifierCopy
import BtcLean.Impl.ISA.RV64.ExecuteCheckSigLoop

/-!
  # The two RV64 opcodeCheckSig result loops

  Checked claims:
  * The same instructions occur at both linked sites.
  * A group moves eight words and branches on the end pointer.
  * Four more words follow the loop.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {m heap : Memory} {r q : Nat → Word}
  {sp vm ra g : Word} {s t u v : State}

variable {site src dst : Word}

private def copySites := isa_region btcdRV64OpcodeCheckSig 1738 108

/-- The handler uses the same 108 bytes for both result copies. -/
def moveCode := copySites.val

/-- Both loops, their branches and their four-word tails match byte for byte. -/
theorem moveCode_eq :
    moveCode = ISA.region btcdRV64OpcodeCheckSig 1738 108 ∧
    moveCode = ISA.region btcdRV64OpcodeCheckSig 1856 108 :=
  ⟨copySites.property, (isa_region btcdRV64OpcodeCheckSig 1856 108).property⟩

/-- The two copies are fetched from the linked opcode and neither
destination intersects the instructions. -/
theorem moveSite (mapped : Mapped btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig m)
    (ex : TextAccess p btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size)
    (chosen : site = btcdRV64OpcodeCheckSigBase + 1738 ∨
      site = btcdRV64OpcodeCheckSigBase + 1856)
    (safe : DisjointRead dst 288 btcdRV64OpcodeCheckSigBase btcdRV64OpcodeCheckSig.size) :
    Mapped site moveCode m ∧ TextAccess p site moveCode.size ∧
    DisjointRead dst 288 site moveCode.size := by
  rcases chosen with rfl | rfl
  · rw [moveCode_eq.1]
    exact ⟨region_mapped mapped 1738 108, ⟨by decide, region_span ex.2 (off := 1738)
      (len := 108) (by decide)⟩, region_apart safe (off := 1738) (len := 108) (by decide)⟩
  · rw [moveCode_eq.2]
    exact ⟨region_mapped mapped 1856 108, ⟨by decide, region_span ex.2 (off := 1856)
      (len := 108) (by decide)⟩, region_apart safe (off := 1856) (len := 108) (by decide)⟩

private theorem moveStep {pc x z : Word} {n j : Nat} {post : State → Prop}
    (code : Mapped site moveCode (copyVerifier m src dst j))
    (safe : DisjointRead dst n site moveCode.size)
    (read : Span p.readable src n) (write : Span p.writable dst n)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0)
    (load : x = src + word (8 * j)) (save : z = dst + word (8 * j))
    (fits : 8 * j + 8 ≤ n)
    (go : Mapped site moveCode (copyVerifier m src dst (j + 1)) →
      CheckedArrives p ⟨pc, r, copyVerifier m src dst (j + 1)⟩ post) :
    DataAccess p.readable x 8 ∧ DataAccess p.writable z 8 ∧
      CheckedArrives p ⟨pc, r, storeLE 8 (copyVerifier m src dst j)
        z (readLE (copyVerifier m src dst j) x 8)⟩ post := by
  rw [load, save]
  have le : (word (8 * j)).toNat + 8 ≤ n := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  have even : (word (8 * j)).toNat % 8 = 0 := by
    simp only [word, BitVec.toNat_ofNat]
    omega
  exact ⟨Spend.rvSlot read a le (by decide) even, Spend.rvSlot write b le (by decide) even,
    go (code.afterStore 8 _ (safe.storeField _ _ fits))⟩

/-- Eight pairs of loads and stores advance both pointers by 64
bytes and branch on the actual source limit. -/
theorem moveGroup (mapped : Mapped site moveCode m)
    (ex : TextAccess p site moveCode.size)
    (safe : DisjointRead dst 64 site moveCode.size)
    (read : Span p.readable src 64) (write : Span p.writable dst 64)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0) (fromPtr : r 8 = src) (toPtr : r 7 = dst) :
    CheckedArrives p ⟨site + 0, r, m⟩ (fun t =>
      t.pc = (if r 6 = src + 64 then site + 76 else site) ∧
      t.regs 8 = src + 64 ∧ t.regs 7 = dst + 64 ∧ t.regs 6 = r 6 ∧
      SignatureRegs r t.regs ∧ t.mem = copyVerifier m src dst 8) := by
  have img : Mapped site moveCode (copyVerifier m src dst 0) := mapped
  iterate 8
    rv_block img
    simp only [fromPtr, toPtr, store64]
    apply moveStep img safe read write a b (by first | rfl | simp [word])
      (by first | rfl | simp [word]) (by decide)
    intro img
  rv_block img
  simp only [fromPtr, toPtr, BitVec.reduceNeg, BitVec.reduceAdd]
  refine ⟨_, .refl, ?_, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  simp only [bne_iff_ne, Ne, ite_not, BitVec.add_zero]
  split <;> rfl

/-- The four tail pairs copy the last 32 bytes and preserve the interface. -/
theorem moveEnd (mapped : Mapped site moveCode m)
    (ex : TextAccess p site moveCode.size)
    (safe : DisjointRead dst 32 site moveCode.size)
    (read : Span p.readable src 32) (write : Span p.writable dst 32)
    (a : src.toNat % 8 = 0) (b : dst.toNat % 8 = 0) (fromPtr : r 8 = src) (toPtr : r 7 = dst) :
    CheckedArrives p ⟨site + 76, r, m⟩ (fun t =>
      t.pc = site + 108 ∧
      SignatureRegs r t.regs ∧ t.mem = copyVerifier m src dst 4) := by
  have img : Mapped site moveCode (copyVerifier m src dst 0) := mapped
  iterate 4
    rv_block img
    simp only [fromPtr, toPtr, store64]
    apply moveStep img safe read write a b (by first | rfl | simp [word])
      (by first | rfl | simp [word]) (by decide)
    intro img
  exact ⟨_, .refl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

end BtcLean.Impl.ISA.RV64.Execute
