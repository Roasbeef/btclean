import BtcLean.Impl.ISA.RV64.EngineWitnessSigningCompactEntry

/-!
  # The actual RV64 CompactSize payload reaches SHA

  Checked claims:
  * The checked marker arm calls the live receiver with exactly one or three bytes.
  * Both writes retain the installed code, guard and incoming stream.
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

/-- The selected encoder call reaches the SHA method on the exact
payload with distinct return links for its two encoding branches. -/
structure CompactSend (sp link : Word) (n : Nat) (s t : State) : Prop where
  /-- The checked prefix includes the indirect invocation. -/
  trace : CheckedTrace permissions s t
  /-- The live method table determines the SHA call. -/
  pc : t.pc = btcdRV64ShaWriteBase ∧ t.regs 5 = btcdRV64ShaWriteBase
  /-- The actual link depends on the measured count. -/
  ret : t.regs 1 = compactLink (word n)
  /-- The frame and thread belong to the initial caller. -/
  caller : t.regs 2 = sp ∧ t.regs 27 = 0x6000
  /-- The receiver and short slice name the original allocated records. -/
  args : t.regs 10 = hashPtr ∧ t.regs 11 = buffer ∧
    t.regs 12 = compactLength (word n) ∧ t.regs 13 = 8
  /-- The entire effect is the local frame and emitted count bytes. -/
  mem : t.mem = compactBytes (compactSaved s.mem sp link writerPtr hashPtr buffer) buffer (word n)

/-- The measured entry and the live stream suffice to reach the dynamic
SHA call on the actual compact encoding of that count. -/
theorem CompactEntry.send (entry : CompactEntry sp link n s)
    (ready : WireWriter s.mem prior) :
    ∃ t, CompactSend sp link n s t ∧ WireWriter t.mem prior := by
  obtain ⟨a, first, pc, top, g, tag, receiver, count, addr, cap, mem⟩ := entry.prepare ready
  have step : Framed s.mem a.mem sp 88 := mem.symm ▸ compactSaved_frame _ _ _ _
  have held := ready.stack step (by have := entry.room.1; omega) entry.room.2.1
  have image := SigningSerial.compact held.linked
  obtain ⟨b, stores, atCall, base, thread, itab, hash, dst, full, same⟩ :=
    compactFill image.1 image.2.1
      (by rw [addr]; exact separate (by decide) (by decide +kernel) (by decide))
      (by rw [addr]; exact ready.fresh.2.1) (by rw [addr]; exact ready.fresh.2.2.1) cap
  rw [count, ← pc] at stores
  rw [count] at atCall
  rw [addr, count] at same
  have live := held.buffered (heap := b.mem) (same.symm ▸ compactBytes_frame _ _)
  have method := SigningSerial.compact live.linked
  have target := itab.trans tag
  obtain ⟨t, call, dest, ret, sp', g', code, rcvr, data, len, space, endMem⟩ :=
    compactCall (entry := btcdRV64ShaWriteBase) (r := b.regs) (word n) method.1 method.2.1
      (by rw [target]; exact ⟨by decide, readable (by decide)⟩) (by rw [target]; exact live.table)
  rw [← atCall] at call
  rw [mem] at same
  exact ⟨t, ⟨(first.trans stores).trans call, ⟨dest, code⟩, ret,
    ⟨sp'.trans (base.trans top), g'.trans (thread.trans g)⟩,
    ⟨rcvr.trans (hash.trans receiver), data.trans (dst.trans addr), len,
      space.trans (full.trans cap)⟩,
    endMem.trans same⟩, endMem.symm ▸ live⟩

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
