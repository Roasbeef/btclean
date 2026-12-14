import BtcLean.Impl.ISA.RV64.EvalPayloadAppendRuntime

/-!
  # Returning to the RV64 interpreter from the second insertion

  The caller has reached the full-stack insertion with a fresh
  reader and one copied item. The helper must relocate the old
  header and retire its array before installing the new one.

  Checked claims:
  * After two allocations, the inline or library copy and sized
    delete, the checked return restores the caller.
  * All live executable images survive the insertion.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.Payload

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 65536

variable {p : Permissions} {live : Word → Prop} {response : State → Option State}
  {base bias fn sp guard canary data stop cursor buf fresh ptr dest array addr a : Word}
  {r regs : Nat → Word} {m heap : Memory} {s t u v : State} {cap n k : Nat}
  {token item : Script.Token} {op next : UInt8} {tail rest suffix bytes : List UInt8}

open StackCopy (beforeMove bothArrays afterMove ToRelease ViaRelease Grown)

/-- The second insertion includes relocation, release of the old
24-byte array and a decoded return to the linked interpreter. -/
def ViaAppend (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (base fn sp fresh dest array addr : Word) (n : Nat) (u v : State) : Prop :=
  ∃ moved back last,
    ToRelease p live response (base + -0x4b752) fn (sp + -112) fresh array dest addr 1 n
      u moved ∧
    ViaRelease p (afterMove live array addr 1 n) response (base + -0x4b752) (sp + -112)
      fresh 1 moved back ∧
    CheckedTrace p back last ∧ (∃ width, fetch last = some (.jalr 0 1 0, width)) ∧
    CheckedStep p last v

/-- Any live executable image remains mapped through allocation,
the optional library response, relocation, deletion and return. -/
theorem ViaAppend.mapped {code : Array (BitVec 8)}
    (run : ViaAppend p live response base fn sp fresh dest array addr n u v)
    (image : Text.Mapped a code u.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code v.mem := by
  obtain ⟨_, _, _, ⟨_, copied, ⟨_, alloc, data⟩, move, trace, _⟩,
    ⟨_, request, _, resume⟩, tail, _, step⟩ := run
  have first := StackCopy.beforeMove_prior (old := fresh) (count := 1) span
  have both : Span (bothArrays live fresh array 1) a code.size :=
    first.mono (fun _ h => .inl h)
  have before := data.mapped (alloc.mapped image ex first) ex both
  have kept : Text.Mapped a code copied.mem := by
    unfold StackCopy.ViaCopy at move
    split at move
    · exact move.mapped before ex.2
    obtain ⟨_, path, _, _, _, _, _, _, saved, _⟩ := move
    exact saved.2.2.mapped both (path.mapped before ex.2)
  have prior := request.1.mapped (trace.mapped kept ex.2) ex.2
  exact CheckedTrace.mapped (tail.tail step)
    (resume.2.2.mapped (StackCopy.afterMove_prior span) prior) ex.2

/-- From the reached second call the linked helper publishes a
two-element array and returns. The entire old header is releasable.
Both payloads and the reader remain protected across that release. -/
theorem append
    (copy : Eval.Copy.Inputs p live m r (bias + coreRV64EvalScriptBase) sp guard canary)
    (env : Inputs p live m (bias + coreRV64EvalScriptBase) sp guard data k)
    (maximum : Span live (bias + coreRV64EvalScriptBase + -0x4b752 + 0x2f9a5a#64)
      coreRV64VectorMax.size)
    (tables : AppendTables p live m (bias + coreRV64EvalScriptBase) sp r)
    (lib : AppendLibrary p live bias fn sp r m item.data.length)
    (pos : 0 < item.data.length) (bound : item.data.length ≤ 520)
    (path : ReachedAppend p live response (bias + coreRV64EvalScriptBase) fn sp buf fresh ptr
      dest bytes.length item.data.length ⟨bias + coreRV64EvalScriptBase, r, m⟩ t)
    (state : ReadBack p live (bias + coreRV64EvalScriptBase) sp guard canary cursor stop
      dest fresh ptr cap r bytes (next :: rest) m t)
    (steps : CheckedTrace p t u)
    (site : NextCopy (bias + coreRV64EvalScriptBase) sp stop cursor dest fresh cap
      r item t.mem u)
    (room : item.data.length ≤ cap)
    (old : Heap.Fresh (appending live ptr dest bytes.length cap) p.readable p.writable 0 0
      fresh 24)
    (reader : Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 dest cap)
    (calls : AppendRuntime p (appending live ptr dest bytes.length cap) response
      (bias + coreRV64EvalScriptBase) fn sp fresh dest item.data.length u) :
    let extra := appending live ptr dest bytes.length cap
    ∃ array addr v,
      ViaAppend p extra response (bias + coreRV64EvalScriptBase) fn sp fresh dest array addr
        item.data.length u v ∧
      Heap.Fresh (beforeMove extra fresh 1) p.readable p.writable 0 0 array 48 ∧
      Heap.Fresh (bothArrays extra fresh array 1) p.readable p.writable 0 0 addr item.data.length ∧
      Span (fun a => ¬afterMove extra array addr 1 item.data.length a) fresh 24 ∧
      Grown extra u.regs (sp + -112) fresh array addr 1 u.mem item.data v := by
  have setup := appendInputs copy env maximum tables (deleteAt bias) path state steps site old
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, kept, _⟩ := state
  obtain ⟨pc, _, _, _, _, _, _, _, _, _, _, payload, same⟩ := site
  rw [← same] at kept
  obtain ⟨header, dataCall, bulk, release⟩ := calls
  have resolved := lib.after path steps kept copy.copy.write bulk
  have source : Span (appending live ptr dest bytes.length cap) dest item.data.length := by
    simpa [appending] using (bufferLive reader).field 0 item.data.length (by omega)
  have read : Span p.readable dest item.data.length := by
    simpa using reader.1.2.1.field 0 item.data.length (by omega)
  have sep := (Output.narrow (reader.apart (env.child.mono fun _ h => Or.inl h)) room).flip
  rw [(copyTarget bias).1] at setup pc header dataCall release
  have start : (⟨bias + coreRV64StackCopyBase, u.regs, u.mem⟩ : State) = u := by
    rw [← pc]
  rw [← start] at header dataCall release
  obtain ⟨array, addr, moved, back, before, block, bytes, free, via, last, v,
    trace, ret, step, grown⟩ :=
    StackCopy.returns_growth setup payload source read sep pos bound header dataCall
      resolved release
  refine ⟨array, addr, v, ⟨moved, back, last, ?_, ?_, trace, ret, step⟩,
    block, bytes, free, grown⟩
  · rw [(copyTarget bias).1, ← start]
    exact before
  · rw [(copyTarget bias).1]
    exact via

end BtcLean.Impl.ISA.RV64.Eval.Payload
