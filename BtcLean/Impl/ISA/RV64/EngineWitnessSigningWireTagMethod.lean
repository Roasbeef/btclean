import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireTagChoose

/-!
  # The linked RV64 PutUint32 entry

  Checked claims:
  * The original byte-order table supplies the measured method.
  * Both active slice bounds and the loaded UInt32 method word reach the callee.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {baseMem : Memory}

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- The checked indirect call carries four writable bytes and the
measured signing method with both outer links retained. -/
structure TagMethod (baseMem : Memory) (method : UInt8) (prior : List UInt8)
    (k : State) : Prop where
  /-- The caller holds the original stream and the allocation. -/
  live : FastLive baseMem method prior k.mem
  /-- The indirect call enters the actual little-endian encoder. -/
  pc : k.pc = btcdRV64PutUint32Base
  /-- The measured return address is in the fast encoder. -/
  link : k.regs 1 = btcdRV64BinaryFastBase + 1288
  /-- The fast encoder stack and goroutine enter the method. -/
  caller : k.regs 2 = fastSP ∧ k.regs 27 = 0x6000
  /-- The pointer receiver names the actual zero-sized order object. -/
  order : k.regs 10 = btcdRV64ZeroBase
  /-- The allocation and its two measured bounds reach the callee. -/
  slice : k.regs 11 = tagPtr ∧ k.regs 12 = 4 ∧ k.regs 13 = 4
  /-- The final value is the low word of the method, including all flag bits. -/
  value : (k.regs 14).truncate 32 = method.toUInt32.toBitVec

/-- The original table supplies the checked indirect target. The
actual source load still reads the full four-byte signing method. -/
theorem FastLive.dispatch (now : FastLive baseMem method prior t.mem)
    (pc : t.pc = btcdRV64BinaryFastBase + 82)
    (top : t.regs 2 = fastSP) (thread : t.regs 27 = 0x6000) (args : FastArgs t.regs) :
    ∃ k, CheckedTrace permissions t k ∧ TagMethod baseMem method prior k := by
  obtain ⟨u, path, loc, sp, gor, ptr, len, cap, table, order, src, mem⟩ := now.choose pc args
  have live : FastLive baseMem method prior u.mem := mem.symm ▸ now
  have code := live.held.ready.pool.binaryFast
  obtain ⟨k, methodCall, addr, link, stack, g, obj, p, n, c, tag, eq⟩ :=
    wireTagMethod (r := u.regs) code.1 code.2.1
      (by rw [src]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [table]; exact ⟨by decide, readable (by decide)⟩)
      (by rw [table]; exact live.held.ready.pool.putUint32Slot)
  rw [← loc] at methodCall
  refine ⟨k, path.trans methodCall, eq.symm ▸ live, addr, link,
    ⟨stack.trans (sp.trans top), g.trans (gor.trans thread)⟩, obj.trans order,
    ⟨p.trans ptr, n.trans len, c.trans cap⟩, ?_⟩
  rw [tag, src]
  obtain ⟨_, _, _, _, _, _, _, _, value⟩ := live.held.slots
  exact value

/-- The actual allocation continuation leads through the complete
fast-dispatch path and ends at the linked PutUint32 method. -/
theorem TagReady.invoke (entry : TagReady baseMem method prior b) :
    ∃ k, CheckedTrace permissions b k ∧ TagMethod baseMem method prior k := by
  obtain ⟨s, call, held, pc, link, top, thread, args⟩ := entry.fast
  obtain ⟨t, start, live, loc, sp, gor, arg⟩ := held.activate pc link top thread args
  obtain ⟨k, steps, req⟩ := live.dispatch loc sp gor arg
  exact ⟨k, call.trans (start.trans steps), req⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
