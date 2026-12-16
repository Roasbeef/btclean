import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagChoose

/-!
  # The actual x86-64 little-endian method arguments

  Checked claims:
  * The loaded byte-order slot and copied tag are used under the original grants.
  * The same nested writer and fast encoder frames survive the +1187 push.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}

variable {sp : Word} {origin : Memory}

/-- The measured little-endian method receives the live writer,
the allocated slice and the complete uint32 method argument. -/
structure TagMethod (origin : Memory) (p : Permissions) (method : UInt8) (prior : List UInt8)
    (k : State) : Prop where
  /-- Both outer callers can resume with the actual stream and arguments. -/
  live : FastLive origin p method prior k.mem
  /-- The measured indirect target is the little-endian entry. -/
  pc : k.pc = btcdAMD64PutUint32Base
  /-- The pushed address resumes the fast encoder. -/
  link : readLE k.mem (fastSP - 8) 8 = btcdAMD64BinaryFastBase + 1187
  /-- The BP and stack agree with the active checked caller. -/
  caller : k.regs 4 = fastSP - 8 ∧ k.regs 5 = fastSP + 192 ∧
    k.regs 14 = 0x6000 ∧ k.regs 46 = 0 ∧ k.regs 47 = 0
  /-- The order receiver is the actual nonzero address for the empty value. -/
  order : k.regs 0 = btcdAMD64ZeroBase
  /-- Both bounds match the four newly allocated bytes. -/
  slice : k.regs 3 = tagPtr ∧ k.regs 1 = 4 ∧ k.regs 7 = 4
  /-- SI supplies the complete encoded method, including the high flag bit. -/
  value : (k.regs 6).truncate 32 = method.toUInt32.toBitVec

/-- The actual method pointer is loaded from the original table.
The caller's four-byte copy supplies the checked argument in SI. -/
theorem FastLive.dispatch (space : TxCopy.Buffers permissions body)
    (now : FastLive origin (hashAccess space.outputs.grant) method prior t.mem)
    (pc : t.pc = btcdAMD64BinaryFastBase + 115)
    (sp : t.regs 4 = fastSP) (base : t.regs 5 = fastSP + 192) (gor : t.regs 14 = 0x6000)
    (low : t.regs 46 = 0) (high : t.regs 47 = 0) (args : FastArgs t.regs) :
    let access := hashAccess space.outputs.grant
    ∃ k, CheckedTrace access t k ∧ TagMethod origin access method prior k
      ∧ k.fsBase = t.fsBase := by
  obtain ⟨u, jump, addr, top, bp, thread, seg, lo, hi, actual, eq⟩ := now.choose space pc args
  have prev := wirePrior space
  have live : FastLive origin (hashAccess space.outputs.grant) method prior u.mem := eq.symm ▸ now
  have img := wireLoaded space live.held.data.pool.binaryFast
  obtain ⟨p, n, c, tab, recv, desc, arg⟩ := actual
  have stack := top.trans sp
  obtain ⟨_, k, call, pos, pointer, b, g, fs, l, h, obj, ptr, len, cap, value, mem⟩ :=
    wireTagMethod (p := hashAccess space.outputs.grant) (r := u.regs)
      (f := u.flags) (fs := u.fsBase) img.1 img.2.1
      (by rw [arg]; exact cloneRead prev (by decide))
      (by rw [tab]; exact cloneRead prev (by decide))
      (by rw [stack]; exact wireWritable prev (by decide) (by decide))
      desc (by rw [tab]; exact live.held.data.pool.putUint32Slot)
  rw [← addr] at call
  rw [stack] at pointer mem
  have push : Framed u.mem k.mem (fastSP - 8) 8 := by
    rw [mem]
    exact fun _ _ gap => gap.read_store _ _
  refine ⟨k, jump.trans call, ⟨⟨live.held.stack push (by decide) (by decide),
    (push _ _ (separate (by decide) (by decide) (by decide))).trans live.bp,
    (push _ _ (separate (by decide) (by decide) (by decide))).trans live.link⟩,
    pos, ?_, ⟨pointer, b.trans (bp.trans base), g.trans (thread.trans gor),
      l.trans (lo.trans low), h.trans (hi.trans high)⟩, obj.trans recv,
    ⟨ptr.trans p, len.trans n, cap.trans c⟩, ?_⟩, fs.trans seg⟩
  · rw [mem, readLE_store64]
  rw [value, arg]
  exact live.held.slots.2.2.2.2.2.2.2.2

/-- The actual grant and associated caller reach the little-endian
call with the same receiver and allocated four-byte destination. -/
theorem TagReady.invoke (space : TxCopy.Buffers permissions body)
    (entry : TagReady origin (hashAccess space.outputs.grant) method prior b) :
    let access := hashAccess space.outputs.grant
    ∃ k, CheckedTrace access b k ∧ TagMethod origin access method prior k
      ∧ k.fsBase = b.fsBase := by
  obtain ⟨s, fast, held, entryPC, link, sp, base, gor, fs, low, high, args⟩ := entry.fast space
  obtain ⟨t, start, live, addr, top, bp, g, segment, lo, hi, actual⟩ :=
    held.activate space entryPC link sp base gor low high args
  obtain ⟨k, steps, call, kept⟩ := live.dispatch space addr top bp g lo hi actual
  exact ⟨k, fast.trans (start.trans steps), call, kept.trans (segment.trans fs)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
