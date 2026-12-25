import BtcLean.Crypto.Hash160
import BtcLean.Impl.ISA.StackImages
import BtcLean.Impl.ISA.X86.GoInputs

/-!
  # scriptcrypto.Hash160 called from x86-64 code

  The contract says that the linked routine returns HASH160 of its argument in
  the result slots of the caller. It is an assumption about SHA-256,
  RIPEMD-160 and the Go runtime below them.

  Checked claims:
  * A routine continues with the digest at the start of its own frame.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

/-- The bytes at `a` are HASH160 of the list. -/
def Digest (a : Word) (bytes : List UInt8) (m : Memory) : Prop :=
  ∀ i, i < 20 → m (a + word i) = ((BtcLean.Hash160.hash160 bytes).getD i 0).toBitVec

/-- The library serves every hash for which there is room. The result and the
spilled arguments use 48 bytes of the caller's frame. -/
def Hashes160 (p : Permissions) (lib : Library) (H : GoHeap) (depth fee : Nat) : Prop :=
  ∀ (I : Word → Prop) (start : Memory) (s : State) (bytes : List UInt8),
    GoEnter p H depth 56 btcdAMD64Hash160Base btcdAMD64Hash160 I start s →
    s.regs 3 = word bytes.length → bytes.length ≤ (s.regs 1).toNat → (s.regs 1).toNat < 2 ^ 63 →
    Source p H ⟨s.regs 4, depth, 56⟩ s.mem (s.regs 0) bytes.length →
    Stored (s.regs 0) bytes s.mem → fee ≤ H.room s.mem →
    Answers lib s fun t => Back s t ∧ Digest (s.regs 4 + 8) bytes t.mem ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 48)] fee s.mem t.mem

variable {p : Permissions} {lib : Library} {H : GoHeap} {L : Layout} {sp g ret src room : Word}
  {depth d cost fee : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {bytes : List UInt8} {post : State → Prop}

/-- A routine hashes a slice. -/
theorem hash_call (hashes : Hashes160 p lib H d fee)
    (h : Kept p H L sp g depth I start first l cost m)
    (at_ : Enters btcdAMD64Hash160Base ret sp g m u)
    (text : Linked p I start (btcdAMD64Hash160Base, btcdAMD64Hash160)) (deep : 8 + d ≤ depth)
    (canonical : ret.toNat < 2 ^ 47) (at0 : u.regs 0 = src)
    (at3 : u.regs 3 = word bytes.length) (at1 : u.regs 1 = room)
    (size : bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (source : Source p H ⟨sp, depth, L.top⟩ m src bytes.length) (stored : Stored src bytes m)
    (heap : cost + fee ≤ H.room first) (avoid : Avoid l [(0, 48)] L.top) (fits : 48 ≤ L.frame)
    (next : ∀ t, Runs ret sp g t →
      Kept p H L sp g depth I start first l (cost + fee) t.mem → Digest sp bytes t.mem →
      Served p lib post t) :
    Served p lib post u := by
  have some' : 8 ≤ depth := by omega
  have slots : 56 ≤ 8 + L.top := by unfold Layout.top; omega
  have hidden := at_.hidden h.frame some'
  refine (hashes I start u bytes (at_.enter h.frame text deep slots canonical) at3
    (by rw [at1]; exact size.1) (by rw [at1]; exact size.2)
    (by rw [at0]; exact h.passes at_ deep slots source)
    (by rw [at0]; exact h.bytes at_ some' source stored) (by
      have := h.effect.grown.room
      have := hidden.grown.room
      omega)).run fun t ⟨back, digest, effect⟩ => ?_
  exact next t (at_.back back) (h.called at_ some' effect avoid fits) (at_.up ▸ digest)

end BtcLean.Impl.ISA.X86.PayToHash
