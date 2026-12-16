import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactLinks

/-!
  # The bounded RV64 CompactSize return

  Checked claims:
  * Both return sites use the measured frame and restore the original caller.
  * The nil error and complete appended stream survive the linked return.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {sp link : Word} {n : Nat}

/-- Control after the SHA reply returns to the original count caller. -/
structure CompactExit (sp link : Word) (u v : State) : Prop where
  /-- The callee executes the selected epilogue including the actual RET. -/
  trace : CheckedTrace permissions u v
  /-- The saved link determines the reached PC. -/
  pc : v.pc = link
  /-- The caller regains its stack pointer and goroutine. -/
  caller : v.regs 2 = sp + 40 ∧ v.regs 27 = 0x6000
  /-- The serializer receives the nil interface from the actual writer. -/
  result : v.regs 10 = 0 ∧ v.regs 11 = 0
  /-- The return executes no further stores. -/
  mem : v.mem = u.mem

/-- Each modeled writer response gives a checked callee return with
the measured count appended and the original caller link intact. -/
theorem CompactSend.finish (sent : CompactSend sp link n s t)
    (entry : CompactEntry sp link n s) (ready : WireWriter t.mem prior)
    (reply : ShaWriteGrant scratch (compactLink (word n)) prior payload t u) :
    ∃ v, CompactExit sp link u v ∧ WireWriter v.mem (prior ++ payload) ∧
      CompactLinks sp link s.mem v.mem := by
  have links := (sent.links entry).after entry sent reply
  have full := ready.afterWrite reply sent.caller.1 sent.args.1
    (by have := entry.room.1; omega) (by have := entry.room.2.1; omega)
  have code := SigningSerial.compact full.linked
  have stack := reply.caller.1.trans sent.caller.1
  have thread := reply.caller.2.trans sent.caller.2
  have hi := entry.room.2.1.trans (by decide : serializerSP.toNat ≤ 0x9000)
  obtain ⟨v, run, pc, top, g, tag, obj, mem⟩ :=
    compactReturn (r := u.regs) (word n) link code.1 code.2.1
      (by rw [stack]; exact ⟨entry.room.2.2, readable (by omega)⟩)
      (by rw [stack]; exact links.1) entry.linkWord.2
  rw [← reply.pc] at run
  rw [stack] at top
  exact ⟨v, ⟨run, pc, ⟨top, g.trans thread⟩, ⟨tag.trans reply.result.2.1,
    obj.trans reply.result.2.2⟩, mem⟩, mem.symm ▸ full, mem.symm ▸ links⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
