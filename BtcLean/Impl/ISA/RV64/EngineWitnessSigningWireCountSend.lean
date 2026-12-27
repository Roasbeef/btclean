import BtcLean.Impl.ISA.RV64.EngineWitnessSigningWireCountEntry

/-!
  # The RV64 output count transmission

  Checked claims:
  * The three measured widths reach the same SHA receiver.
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

variable {prior payload : List UInt8} {n extent : Nat} {sp link dst : Word}

/-- All output count arms end at their actual linked continuation. -/
def wireCountLink (n : Nat) : Word :=
  if n < 2 ^ 16 then compactLink (word n) else btcdRV64WriteVarIntBufBase + 248

/-- The sent payload ranges over exactly one, three or five bytes. -/
def wireCountSize (n : Nat) : Word :=
  if n < 2 ^ 16 then compactLength (word n) else 5

/-- The measured buffer is written after the four frame stores. -/
def wireCountBytes (m : Memory) (n : Nat) : Memory :=
  if n < 2 ^ 16 then compactBytes m buffer (word n) else compactFE m buffer (word n)

/-- No count store escapes the actual scratch buffer. -/
theorem wireCountBytes_frame (n : Nat) :
    Framed m (wireCountBytes m n) buffer 8 := by
  unfold wireCountBytes
  split
  · exact compactBytes_frame _ _
  exact compactFE_frame _ _

/-- All three arms reach the actual SHA call with exactly the measured count. -/
structure WireCountSend (sp link : Word) (n : Nat) (s t : State) : Prop where
  /-- The checked prefix includes the indirect invocation. -/
  trace : CheckedTrace permissions s t
  /-- The live method table determines the SHA call. -/
  pc : t.pc = btcdRV64ShaWriteBase ∧ t.regs 5 = btcdRV64ShaWriteBase
  /-- The actual link depends on the measured count. -/
  ret : t.regs 1 = wireCountLink n
  /-- The frame and thread belong to the initial caller. -/
  caller : t.regs 2 = sp ∧ t.regs 27 = 0x6000
  /-- The receiver and short slice name the original allocated records. -/
  args : t.regs 10 = hashPtr ∧ t.regs 11 = buffer ∧
    t.regs 12 = wireCountSize n ∧ t.regs 13 = 8
  /-- The entire effect is the local frame and the emitted count bytes. -/
  mem : t.mem = wireCountBytes (compactSaved s.mem sp link writerPtr hashPtr buffer) n

/-- Counts below 65536 follow the earlier call proof. The FE path
checks the same writer table after depositing the little-endian word. -/
theorem WireCountEntry.send (entry : WireCountEntry sp link n s)
    (ready : WireWriter s.mem prior) :
    ∃ t, WireCountSend sp link n s t ∧ WireWriter t.mem prior := by
  by_cases small : n < 2 ^ 16
  · obtain ⟨t, sent, live⟩ := (entry.narrow small).send ready
    refine ⟨t, ⟨sent.trace, sent.pc, ?_, sent.caller, ?_, ?_⟩, live⟩
    · simpa only [wireCountLink, small, ↓reduceIte] using sent.ret
    · simpa only [wireCountSize, small, ↓reduceIte] using sent.args
    simpa only [wireCountBytes, small, ↓reduceIte] using sent.mem
  obtain ⟨a, first, pc, top, g, tag, receiver, count, addr, cap, mem⟩ :=
    entry.wide ready (Nat.le_of_not_gt small)
  have step : Framed s.mem a.mem sp 88 := mem.symm ▸ compactSaved_frame _ _ _ _
  have held := ready.stack step (by have := entry.room.1; omega) entry.room.2.1
  have image := SigningSerial.compact held.linked
  obtain ⟨b, stores, atCall, base, thread, itab, hash, dst, full, same⟩ :=
    compactWideFill image.1 image.2.1
      (by rw [addr]; exact separate (by decide) (by decide +kernel) (by decide))
      (by rw [addr]; exact ready.fresh.2.1) (by rw [addr]; exact ready.fresh.2.2.1) cap
  rw [← pc] at stores
  rw [addr, count] at same
  have live := held.buffered (heap := b.mem) (same.symm ▸ compactFE_frame _ _)
  have method := SigningSerial.compact live.linked
  have target := itab.trans tag
  obtain ⟨t, call, dest, ret, sp', g', code, rcvr, data, len, space, endMem⟩ :=
    compactWideCall (entry := btcdRV64ShaWriteBase) (r := b.regs) method.1 method.2.1
      (by rw [target]; exact ⟨by decide, readable (by decide)⟩) (by rw [target]; exact live.table)
  rw [← atCall] at call
  rw [mem] at same
  refine ⟨t, ⟨(first.trans stores).trans call, ⟨dest, code⟩, ?_,
    ⟨sp'.trans (base.trans top), g'.trans (thread.trans g)⟩,
    ⟨rcvr.trans (hash.trans receiver), data.trans (dst.trans addr), ?_,
      space.trans (full.trans cap)⟩, ?_⟩, endMem.symm ▸ live⟩
  · rw [wireCountLink, ite_eq_right small]; exact ret
  · rw [wireCountSize, ite_eq_right small]; exact len
  rw [wireCountBytes, ite_eq_right small]
  exact endMem.trans same

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
