import BtcLean.Impl.ISA.X86.EngineWitnessSigningWireTagQuery

/-!
  # The x86-64 size calculation from the loaded uint32 table

  Checked claims:
  * The size helper returns four and an empty slice through the reached +85 link.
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

/-- The caller has received size four and a nil pre-encoded slice. -/
structure TagMeasured (origin : Memory) (method : UInt8)
    (prior : List UInt8) (v : State) : Prop where
  /-- The original writer and channel code remain available. -/
  data : ReleaseData origin v.mem prior
  /-- The actual two older callers remain available. -/
  upper : CallbackSlots v.mem
  /-- The writer's original live pairs and continuation survive. -/
  slots : TagSlots method v.mem
  /-- The measured return reaches the caller's size test. -/
  pc : v.pc = btcdAMD64BinaryWriteBase + 85
  /-- The caller has the same frame, base and thread. -/
  caller : v.regs 4 = tagSP ∧ v.regs 5 = tagSP + 200 ∧
    v.regs 14 = 0x6000 ∧ v.regs 46 = 0 ∧ v.regs 47 = 0
  /-- The returned length is four, and all three slice fields are zero. -/
  result : v.regs 0 = 4 ∧ v.regs 3 = 0 ∧ v.regs 1 = 0 ∧ v.regs 7 = 0

/-- The actual uint32 hash selects the table slot and the checked
pointer comparison returns the size through the original link. -/
theorem TagSize.measure (query : TagSize origin method prior a)
    (space : TxCopy.Buffers permissions body) :
    let access := hashAccess space.outputs.grant
    ∃ u v, CheckedTrace access a u ∧ Returns access u (· = v) ∧
      TagMeasured origin method prior v ∧ v.fsBase = a.fsBase := by
  have prev := wirePrior space
  have img := wireLoaded space query.data.pool.binaryDataSize
  obtain ⟨sp, bp, gor, low, high⟩ := query.caller
  obtain ⟨_, t, first, addr, regs, seg, mem⟩ :=
    wireTagSpill (p := hashAccess space.outputs.grant) (r := a.regs) (f := a.flags)
      (fs := a.fsBase) img.1 img.2.1 (wireWritable prev (by decide) (by decide)) sp query.args.1
  rw [← query.pc] at first
  have frame : Framed a.mem t.mem (tagSP - 8) 24 := by
    rw [mem, tagSpilled]
    iterate 2 apply Framed.write (by decide)
    exact fun _ _ _ => rfl
  have link : readLE t.mem (tagSP - 8) 8 = btcdAMD64BinaryWriteBase + 85 := by
    rw [mem, tagSpilled]
    change readLE _ (tagSP - 8 + 0) 8 = _
    simp (disch := decide) only [DisjointRead.read_field]
    exact query.link
  have data := query.data.stack frame (by decide) (by decide)
  have upper := query.upper.keep frame (by decide)
  have slots := query.slots.keep frame (by decide)
  obtain ⟨_, u, jump, pc, stack, base, g, fs, l, h, ax, out⟩ :=
    wireTagJump (p := hashAccess space.outputs.grant) (r := t.regs) (f := t.flags)
      (fs := t.fsBase) data.pool.binaryDataSize.1 img.2.1
      (cloneRead prev (by decide)) (cloneRead prev (by decide))
      (by rw [regs, query.args.1]) data.pool.uint32Hash data.pool.sizeUint32Slot
  rw [← addr] at jump
  rw [regs] at stack base g l h ax
  have current : ReleaseData origin u.mem prior := out.symm ▸ data
  obtain ⟨before, v, body, fetch, step, pos, top, saved, thr, segment, lo, hi,
      unchanged, size, ptr, len, cap⟩ :=
    wireTagResult (p := hashAccess space.outputs.grant) (r := u.regs) (f := u.flags)
      (fs := u.fsBase) (btcdAMD64BinaryWriteBase + 85) current.pool.binaryDataSize.1 img.2.1
      (cloneRead prev (by decide)) (stack.trans sp) (ax.trans query.args.1)
      (by rw [out, link]) (by decide)
  rw [← pc] at body
  have eq := unchanged.trans out
  exact ⟨u, v, first.trans jump, ⟨before, v, body, fetch, step, rfl⟩,
    ⟨unchanged.symm ▸ current, eq.symm ▸ upper, eq.symm ▸ slots, pos,
      ⟨top, saved.trans (base.trans bp), thr.trans (g.trans gor),
        lo.trans (l.trans low), hi.trans (h.trans high)⟩, size, ptr, len, cap⟩,
    segment.trans (fs.trans seg)⟩

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
