import BtcLean.Impl.ISA.X86.VerifyUnlockAllArgument

/-!
  # The x86-64 legacy SHA-256 Write interface

  Each call passes the same receiver. Its variable input must be
  readable and separate from the receiver, return word and the
  entire four KiB of scratch granted to the nested writer.

  Checked claims:
  * The version CALL has the mapped entry, alignment and readable link.
  * The local input and receiver are disjoint from all nested scratch.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.LegacyHash
open Core.Legacy (checker transaction BodyAt)
open VerifyWitness (sp)

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u t d ctor back call out : State} {tx : Tx} {input : TxIn} {i : Nat} {coin : Coin}

/-- The CompactSize callee's two saved words and forty local bytes. -/
def compactBase : Word := writerLink - 56

/-- A Write inside CompactSize pushes its own link below the frame. -/
def compactLink : Word := compactBase - 8

/-- A checked writer call with an exact return address and a readable
source. The writable receiver and scratch are separate from that input. -/
structure WriterEntry (call : State) (slot link : Word) : Prop where
  /-- The linked target and its full code are executable. -/
  text : call.pc = coreAMD64Sha256WriteBase ∧
    Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write call.mem ∧
    UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size
  /-- The nested call uses an aligned, readable link slot. -/
  top : call.regs 4 = slot ∧ (call.regs 4).toNat % 16 = 8 ∧
    UserSpan permissions.readable (call.regs 4) 8
  /-- The actual return address is canonical and points back into SignatureHash. -/
  back : readLE call.mem (call.regs 4) 8 = link ∧ link.toNat < 2 ^ 47
  /-- FS and DF satisfy the original thread convention. -/
  thread : call.fsBase = 0x6000 ∧ call.directionFlag = false
  /-- The entire nested scratch area below the link is available. -/
  scratch : UserSpan permissions.readable (scratchAt (call.regs 4)) 4096 ∧
    UserSpan permissions.writable (scratchAt (call.regs 4)) 4096 ∧
    DisjointRead (scratchAt (call.regs 4)) 4096 (call.regs 4) 8
  /-- The context may be read and updated without touching scratch or link. -/
  receiver : call.regs 7 = writerContext ∧ UserSpan permissions.readable (call.regs 7) 104 ∧
    UserSpan permissions.writable (call.regs 7) 104 ∧
    DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 7) 104
  /-- The whole input range is readable and separate from all effects. -/
  input : UserSpan permissions.readable (call.regs 6) (call.regs 2).toNat ∧
    DisjointRead (call.regs 7) 104 (call.regs 6) (call.regs 2).toNat ∧
    DisjointRead (scratchAt (call.regs 4)) 4104 (call.regs 6) (call.regs 2).toNat

/-- The fixed receiver and nested stack suffice for any checked
writer call whose exact source and length are readable and separate. -/
theorem writerEntry {slot link : Word}
    (level : slot = writerLink ∨ slot = compactLink ∨
      slot = writerLink - 48 ∨ slot = compactLink - 48)
    (text : call.pc = coreAMD64Sha256WriteBase ∧
      Mapped coreAMD64Sha256WriteBase coreAMD64Sha256Write call.mem ∧
      UserSpan permissions.executable coreAMD64Sha256WriteBase coreAMD64Sha256Write.size)
    (top : call.regs 4 = slot) (back : readLE call.mem slot 8 = link)
    (user : link.toNat < 2 ^ 47)
    (thread : call.fsBase = 0x6000 ∧ call.directionFlag = false)
    (obj : call.regs 7 = writerContext)
    (read : UserSpan permissions.readable (call.regs 6) (call.regs 2).toNat)
    (gap : DisjointRead writerContext 104 (call.regs 6) (call.regs 2).toNat)
    (low : DisjointRead (scratchAt slot) 4104 (call.regs 6) (call.regs 2).toNat) :
    WriterEntry call slot link := by
  refine ⟨text, ?_, by rw [top]; exact ⟨back, user⟩, thread, ?_, ?_, ?_⟩
  · rw [top]
    rcases level with rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, by decide, readable (by decide)⟩
  · rw [top]
    rcases level with rfl | rfl | rfl | rfl
    all_goals exact ⟨readable (by decide), writable (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  · rw [top, obj]
    rcases level with rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, readable (by decide), writable (by decide) (by decide),
      separate (by decide) (by decide) (by decide)⟩
  rw [obj, top]
  exact ⟨read, gap, low⟩

/-- The four-byte version call has the exact checked ABI and full
scratch permissions at the first return site. -/
theorem WriterVersion.entry (h : WriterVersion d ctor back call) :
    WriterEntry call writerLink (coreAMD64SignatureHashBase + 262) := by
  refine writerEntry (.inl rfl) ⟨h.pc, h.text⟩ h.top ?_ (by decide)
    h.thread h.receiver.1 ?_ ?_ ?_
  · rw [h.mem, versionFrame, writerLink, Scan.read_eight]
  all_goals rw [h.args.1, h.args.2]
  · exact readable (by decide)
  all_goals exact separate (by decide) (by decide) (by decide)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
