import BtcLean.Impl.ISA.X86.ExecuteSwitchLive

/-!
  # Reentering x86-64 Step at byte zero of the locking script

  Checked claims:
  * The second script starts with fresh counters, all retained
    headers, all saved caller links and the original protected bytes.
  * The inherited item aliases the original unlocking payload.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE readByte storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {m out : Memory} {r : Nat → Word} {sp fs vm g data : Word}
  {bytes rest : List UInt8} {pos cap : Nat} {token : Script.Token} {s t u : State}
  {ordinal count : Word} {f : Flags}

open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.Core.Heap (Preserved)

variable {live : Word → Prop} {old pair script len sigCap capacity main alt ra : Word}
  {respond : State → Option State}

variable {bp index : Word} {w : State} {d slots : Nat}

variable {tokens prior more : List Script.Token}

open BtcLean.Impl.ISA.RV64.Execute (Plain completedStep completedStep_framed)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)

variable {protect : Word → Prop} {heap : Memory} {buf : Word} {pk : List UInt8}

open RV64.Execute (resetCounters)

private theorem switchedRead {a : Word} {n : Nat} (stack : DisjointRead sp 440 a n)
    (away : DisjointRead vm 440 a n) (m : Memory) (data len cap : Word) :
    readLE (switched m sp vm data len cap) a n = readLE m a n :=
  ((stack.storeField 376 8 (by decide)).read_store _ _).trans
    (lockReceiver_read (fun i hi => le_trans (by decide) (stack i hi)) away _ _ _ _)

private theorem switchedSaved (saved : SavedCalls m sp vm bp ra)
    (apart : DisjointRead sp 440 vm 440) (data len cap : Word) :
    SavedCalls (stepStores (switched m sp vm data len cap) sp vm) sp vm bp ra := by
  obtain ⟨a, b, c, d, e, _⟩ := saved.lock apart data len cap
  simp (disch := decide) only [SavedCalls, stepStores, switched, DisjointRead.read_field,
    Scan.read_eight, a, b, c, d, e]
  trivial

/-- Besides the fresh tokenizer, the engine only changes at the
script index, code separator and reset counters. -/
theorem AtLock.fieldsAt {depth : Word} (entry : AtLock heap sp fs vm g data len capacity t)
    (before : SwitchFields heap sp vm pair data len capacity main bp ra depth)
    (apart : DisjointRead sp 440 vm 440) :
    PushContext t.mem vm 1 ∧ Plain t.mem vm 1 ∧ CleanOff t.mem vm ∧
      SliceAt t.mem (vm + 288) main depth 1003 ∧ readLE t.mem (vm + 160) 8 = 0 ∧
      readLE t.mem (vm + 376) 8 = 0 ∧ readLE t.mem (vm + 168) 8 = 0 := by
  have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440)
      (tok : ∀ i : Fin n, 88 ≤ (off + BitVec.ofNat 64 i.val - 176).toNat) :
      readLE t.mem (vm + off) n = readLE (lockIndex heap vm) (vm + off) n := by
    have gap : DisjointRead sp 440 (vm + off) n := by simpa using apart.field off.toNat n fits
    rw [entry.2.2.2.2.2.2.2.2]
    exact ((gap.storeField 376 8 (by decide)).read_store _ _).trans
      ((lockCopy_framed _ _ _ _ _ (DisjointRead.atOffsets _ tok)).trans
        (scratch_framed _ _ _ _ _ _ _ (fun i hi => le_trans (by decide) (gap i hi))))
  obtain ⟨_, size, _, alt, tap, cond, minimal⟩ := before.context
  obtain ⟨_, _, hash, witness, _⟩ := before.plain
  have head := before.header
  have policy := before.clean
  simp only [SliceAt, BitVec.add_assoc, CleanOff] at head policy
  simp (disch := decide) only [PushContext, Plain, CleanOff, SliceAt, BitVec.add_assoc, same,
    lockIndex, nextIndex, resetCounters, DisjointRead.read_field, Scan.read_eight, size, alt, tap,
    cond, minimal, hash, witness, policy, head.1, head.2.1, head.2.2]
  simp only [true_and, and_true]
  exact ⟨⟨by decide, .inr rfl⟩, by decide⟩

/-- Besides the fresh tokenizer, the engine only changes at the
script index, code separator and reset counters. -/
theorem AtLock.fields (entry : AtLock heap sp fs vm g data len capacity t)
    (before : SwitchFields heap sp vm pair data len capacity main bp ra)
    (apart : DisjointRead sp 440 vm 440) :
    PushContext t.mem vm 1 ∧ Plain t.mem vm 1 ∧ CleanOff t.mem vm ∧
      SliceAt t.mem (vm + 288) main 1 1003 ∧ readLE t.mem (vm + 160) 8 = 0 ∧
      readLE t.mem (vm + 376) 8 = 0 ∧ readLE t.mem (vm + 168) 8 = 0 :=
  entry.fieldsAt before apart

/-- A checked switch establishes the usual Step invariant with a fresh
tokenizer at the inherited depth and all prior headers unchanged. -/
theorem AtLock.readyAt
    (entry : AtLock heap (child old) fs vm g data (word bytes.length) capacity t)
    (before : SwitchFields heap (child old) vm pair data (word bytes.length) capacity
      main bp ra (word d))
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (kept : Preserved live old 296 m heap)
    (depth : d ≤ 1000)
    (free : StackClear live old) (access : StepAccess p (child old) vm g data bytes)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (away : DisjointRead main (24 * 1003) vm 440)
    (nonempty : 0 < bytes.length) (parses : Spend.Parses bytes) :
    PushReady live m old fs vm main bp ra g data 1 bytes 0 capacity.toNat d 0 0 t ∧
    Plain t.mem vm 1 ∧ CleanOff t.mem vm ∧ readLE t.mem (vm + 168) 8 = 0 ∧
    ∀ off n : Nat, off + n ≤ 24 * d →
      readLE t.mem (main + word off) n = readLE heap (main + word off) n := by
  obtain ⟨context, plain, policy, header, idx, ops, separator⟩ := entry.fieldsAt before access.apart
  obtain ⟨pc, top, base, ptr, thread, tls, lo, hi, mem⟩ := entry
  have saved := switchedSaved before.saved access.apart data (word bytes.length) capacity
  have frame : Framed (lockReceiver heap (child old) vm data (word bytes.length) capacity)
      t.mem (child old) 440 := by
    rw [mem]
    exact Framed.write (by decide) (fun _ _ _ => rfl)
  have fresh : Scan.Fresh t.mem (vm + 176) data (word bytes.length)
      (word capacity.toNat) := by
    have same (off : Word) (n : Nat) (fits : off.toNat + n ≤ 440) :=
      frame (vm + off) n (by simpa using access.apart.field off.toNat n fits)
    rw [show word capacity.toNat = capacity by simp [word]]
    simp (disch := decide) only [Scan.Fresh, BitVec.add_assoc, same]
    simpa only [Scan.Fresh, BitVec.add_assoc, lockReceiver, lockTemp] using
      fresh_lockCopy (lockIndex heap vm) (child old) vm data (word bytes.length) capacity
  have now : Preserved live old 296 m t.mem := by
    intro a n alive gap
    rw [mem]
    exact (switchedRead (separate (free _ _ alive gap)) (engine.apart alive) _ _ _ _).trans
      (kept _ _ alive gap)
  have refl : Framed t.mem t.mem (child old) 440 := fun _ _ _ => rfl
  have input := fresh.input refl access.tables access.stackFlag (env.after now).disabled
    (fun i hi => (now.byte ctx.backing ctx.outside.1 hi).trans (ctx.contents i hi))
    (image.afterTables ctx.outside now)
  obtain ⟨_, _, _, _, prev, _, nil⟩ := fresh
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at prev nil
  refine ⟨⟨⟨pc, top, base, ptr, thread, tls, lo, hi⟩, mem.symm ▸ saved, now, context, header,
    ⟨nonempty, parses⟩, input, nil, idx, prev, ops⟩, plain, policy, separator, ?_⟩
  intro off n fits
  rw [mem]
  exact switchedRead (outside.flip.field off n (by omega))
    (away.flip.field off n (by omega)) _ _ _ _

/-- A checked switch establishes the usual Step invariant at depth
one, with a fresh tokenizer and the original payload unchanged. -/
theorem AtLock.ready
    (entry : AtLock heap (child old) fs vm g data (word bytes.length) capacity t)
    (before : SwitchFields heap (child old) vm pair data (word bytes.length) capacity main bp ra)
    (engine : Allocated p live old vm 440)
    (env : Setup p live old m) (image : ParserImage p live m old g)
    (ctx : ParseInput p live m old g data capacity bytes)
    (first : ParseInput p live m old g script sigCap rest)
    (kept : Preserved live old 296 m heap)
    (item : PushItem p heap main script rest.length 0 sigCap.toNat 0 token)
    (free : StackClear live old) (access : StepAccess p (child old) vm g data bytes)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (away : DisjointRead main (24 * 1003) vm 440)
    (nonempty : 0 < bytes.length) (parses : Spend.Parses bytes) :
    PushReady live m old fs vm main bp ra g data 1 bytes 0 capacity.toNat 1 0 0 t ∧
    Plain t.mem vm 1 ∧ CleanOff t.mem vm ∧ readLE t.mem (vm + 168) 8 = 0 ∧
    PushItem p t.mem main script rest.length 0 sigCap.toNat 0 token := by
  obtain ⟨stage, plain, policy, sep, same⟩ :=
    entry.readyAt (d := 1) before engine env image ctx kept (by decide)
      free access outside away nonempty parses
  exact ⟨stage, plain, policy, sep, item.keep first kept stage.kept same⟩

end BtcLean.Impl.ISA.X86.Execute
