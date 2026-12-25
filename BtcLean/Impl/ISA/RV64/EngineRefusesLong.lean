import BtcLean.Impl.ISA.RV64.BuildWitnessImage
import BtcLean.Impl.ISA.RV64.EngineLongBox
import BtcLean.Impl.ISA.RV64.EnginePushLoop
import BtcLean.Impl.ISA.RV64.EngineRefusesParse
import BtcLean.Impl.ISA.Spend.ScriptTooLong

/-!
  # NewEngine refuses every spend with a script of more than 10,000 bytes on RV64

  Checked claims:
  * When the input script is too long, NewEngine returns an error, and the Script rule refuses
    the spend. The output script can be anything. If it is an active P2SH output, the input
    script must be push-only, because the test for that comes first.
  * The same holds for a complete input script of at most 10,000 bytes and an output script that
    is too long.
-/

namespace BtcLean.Impl.ISA.RV64.NewEngine

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Core.Heap (Preserved)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Script
open BtcLean.Serialize

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {sp vm pair : Word}
  {r : Nat → Word} {respond : State → Option State} {flags : Script.Flags} {coins : List Coin}
  {i : Nat} {tx : Tx} {input : TxIn} {coin : Coin} {sig pk : List UInt8} {s : State}
  {verdict : Bool}

/-- NewEngine has returned the error for a script that is too long, and its caller does not
call Execute. -/
def TooLong (live : Word → Prop) (m : Memory) (r : Nat → Word) (sp : Word) (verdict : Bool)
    (t : State) : Prop :=
  t.pc = r 1 ∧ t.regs 2 = r 2 ∧ t.regs 27 = r 27 ∧
  t.regs 10 = 0 ∧ t.regs 11 = btcdRV64ErrorITabBase ∧ t.regs 12 ≠ 0 ∧
  Mapped btcdRV64ErrorITabBase btcdRV64ErrorITab t.mem ∧
  DisjointRead sp 296 (t.regs 12) 24 ∧
  Spend.ErrorAt t.mem (t.regs 12) 13 0x5b29e3 49 ∧ Preserved live sp 296 m t.mem ∧
  ∀ execute : Word → Bool, (if t.regs 11 = 0 then execute (t.regs 10) else false) = verdict

/-- Two allocations, the copy of the error for a script that is too long, and the return. -/
def RejectedLong (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) (verdict : Bool) : Prop :=
  ∃ vm pair s t, ViaPair p live respond sp vm pair r m s ∧
    s.pc = btcdRV64ConvTBase ∧ Mapped btcdRV64ConvTBase btcdRV64ConvT s.mem ∧
    s.regs 2 = sp ∧ s.regs 1 = btcdRV64NewEngineBase + 984 ∧
    s.regs 10 = errorType btcdRV64ErrorITab ∧ s.regs 11 = sp + 136 ∧
    Span p.readable (s.regs 11) 24 ∧ Spend.ErrorAt s.mem (s.regs 11) 13 0x5b29e3 49 ∧
    respond s = some t ∧ Returns p t (TooLong live m r sp verdict)

/-- From the two allocations on, the runtime copies an error. -/
def LongRuntime (p : Permissions) (live : Word → Prop) (respond : State → Option State)
    (sp : Word) (r : Nat → Word) (m : Memory) : Prop :=
  ∀ vm pair s, ViaPair p live respond sp vm pair r m s → Runtime p respond live s

private theorem longWord (long : 10000 < sig.length) (bound : sig.length < 2 ^ 63) :
    word sig.length ≠ 0 := by
  intro zero
  have h := congrArg BitVec.toNat zero
  rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  change sig.length = 0 at h
  omega

/-- A loop test that finds a script that is too long ends in the error return. -/
theorem refuseLong {regs : Nat → Word} {heap : Memory} {cursor script cap : Word} {j n : Nat}
    (path : ViaPair p live respond sp vm pair r m ⟨btcdRV64NewEngineBase + 894, regs, heap⟩)
    (env : Setup p live sp m) (image : BuildWitness.Image p live m sp)
    (runtime : LongRuntime p live respond sp r m) (stack : r 2 = sp + 200)
    (even : r 1 &&& ~~~1 = r 1) (kept : Preserved live sp 296 m heap)
    (link : readLE heap sp 8 = r 1) (read : Span p.readable cursor 24)
    (aligned : cursor.toNat % 8 = 0) (slice : SliceAt heap cursor script (word n) cap)
    (top : regs 2 = sp) (thread : regs 27 = r 27) (ptr : regs 10 = cursor)
    (index : regs 11 = word j) (range : j < 2) (long : 10000 < n) (bound : n < 2 ^ 63) :
    RejectedLong p live respond sp r m false := by
  have code := (env.after kept).engine
  have jump := image.jump.after kept
  obtain ⟨call, run, dest, back, pos, tls, ty, src, frame, saved, value⟩ :=
    requestLongError code.1 code.2.1 code.2.2.2 jump.1 jump.2.1 jump.2.2.2 env.write env.aligned
      read aligned slice top ptr index range long bound
  have whole := path.append run
  have current := kept.trans (Core.Heap.of_framed frame)
  have box := (image.box.after current).1
  have args : Span p.readable (call.regs 11) 24 := by
    rw [src]
    exact env.read.field 136 24 (by decide)
  rw [← src] at value
  obtain ⟨⟨pc, rs, out⟩, response, ⟨next, rsp, g, preserve⟩, copy⟩ :=
    runtime vm pair call whole call .refl dest box ty args
  refine ⟨vm, pair, call, _, whole, dest, box, pos, back, ty, src, args, value, response, ?_⟩
  dsimp only at next rsp g preserve copy
  rw [back] at next
  subst pc
  rw [pos] at rsp copy
  have stable := current.respond preserve
  have old : readLE out sp 8 = r 1 := (preserve.read env.frame.1).trans (saved.trans link)
  have slot : DataAccess p.readable sp 8 :=
    ⟨env.aligned, by simpa using env.read.field 0 8 (by decide)⟩
  obtain ⟨before, t, trace, dec, step, dest, top', tg', mem, nil, tab, obj⟩ :=
    leaveLongError (env.after stable).engine.1 code.2.1 rsp old even slot
  refine ⟨before, t, trace, dec, step, ?_⟩
  unfold TooLong
  rw [mem, obj, tab]
  refine ⟨dest, top'.trans stack.symm, tg'.trans (g.trans (tls.trans thread)), nil, rfl,
    copy.1.1, (image.table.after stable).1, copy.2.2.1, copy.fields value, stable, ?_⟩
  exact fun execute => ite_eq_right (by decide)

/-- NewEngine refuses a spend with an input script of more than 10,000 bytes, and so does the
Script rule. The output script is not an active P2SH output. -/
theorem refuses_long_input (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (outside : OutsideHash p live m sp r) (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (objects : Objects p live respond sp r m) (image : BuildWitness.Image p live m sp)
    (runtime : LongRuntime p live respond sp r m) (long : 10000 < sig.length)
    (bound : sig.length < 2 ^ 63) :
    RejectedLong p live respond sp r m (scriptCheck flags coins i tx) := by
  subst left
  rw [Spend.scriptCheck_tooLong flags ordered selected spent (.inl long)]
  obtain ⟨vm, pair, ⟨pc, rs, heap⟩, path, start⟩ := enterOutside env e
    (.inl (longWord long bound)) clean push outside stack guard room objects
  obtain ⟨addr, top, g, ptr, idx, _, alloc, _, unlock, _, _, _, saved, kept⟩ := start
  dsimp only at addr top g ptr idx unlock saved kept
  subst pc
  exact refuseLong path env image runtime stack even kept (by simpa using saved.link)
    (by simpa using alloc.1.2.1.field 0 24 (by decide)) alloc.2.2.1 unlock top g ptr
    (idx.trans (by decide)) (by decide : 0 < 2) long bound

/-- The same for an active P2SH output. The input script is push-only. -/
theorem refuses_long_redeem (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (left : input.scriptSig.code.val = sig) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      sig.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0)
    (active : ((r 15).truncate 32).zeroExtend 64 &&& 1 ≠ 0) (stack : r 2 = sp + 200)
    (even : r 1 &&& ~~~1 = r 1) (objects : Objects p live respond sp r m)
    (apart : ∀ vm t, ViaObject p live respond sp (r 27) (btcdRV64NewEngineBase + 226)
      btcdRV64EngineTypeBase btcdRV64EngineType 440 vm ⟨btcdRV64NewEngineBase, r, m⟩ t →
      DisjointRead (child sp) 248 vm 440)
    (free : StackClear live sp) (parser : ParserImage p live m sp (r 27))
    (scanner : PushImage p live m sp)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (second : ParseInput p live m sp (r 27) (r 10) (r 12) pk) (size : r 11 = word pk.length)
    (hash : isPayToScriptHash pk = true) (valid : isPushOnly sig = true)
    (image : BuildWitness.Image p live m sp) (runtime : LongRuntime p live respond sp r m)
    (long : 10000 < sig.length) (bound : sig.length < 2 ^ 31) :
    RejectedLong p live respond sp r m (scriptCheck flags coins i tx) := by
  subst left
  rw [Spend.scriptCheck_tooLong flags ordered selected spent (.inl long)]
  obtain ⟨vm, t, path, marked⟩ := requestScriptsHash env e clean push active stack objects.1
    apart free parser scanner first second size hash bound valid
  obtain ⟨pair, ⟨pc, rs, heap⟩, last, start⟩ := marked.toLoop env (objects.2 vm t path)
  obtain ⟨addr, top, g, ptr, idx, _, alloc, _, unlock, _, _, _, saved, kept⟩ := start
  dsimp only at addr top g ptr idx unlock saved kept
  subst pc
  exact refuseLong ⟨t, path, last⟩ env image runtime stack even kept (by simpa using saved.link)
    (by simpa using alloc.1.2.1.field 0 24 (by decide)) alloc.2.2.1 unlock top g ptr
    (idx.trans (by decide)) (by decide : 0 < 2) long (by omega)

/-- NewEngine refuses a spend with an output script of more than 10,000 bytes, and so does the
Script rule. The input script is complete and has at most 10,000 bytes. -/
theorem refuses_long_output (ordered : coins.length = tx.body.inputs.val.length)
    (selected : tx.body.inputs.val[i]? = some input) (spent : coins[i]? = some coin)
    (right : coin.output.scriptPubKey.code.val = pk) (env : Setup p live sp m)
    (e : Spend.Entry (DataAccess p.readable) m sp (r 13) (r 14) i tx.body.inputs.val.length
      sig.length)
    (size : r 11 = word pk.length)
    (clean : ((r 15).truncate 32).zeroExtend 64 &&& 32 = 0)
    (push : ((r 15).truncate 32).zeroExtend 64 &&& 1024 = 0) (stack : r 2 = sp + 200)
    (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (sp + 128).toNat) (even : r 1 &&& ~~~1 = r 1)
    (objects : Objects p live respond sp r m) (parser : ParserImage p live m sp (r 27))
    (free : StackClear live sp)
    (apart : ∀ vm pair t, ViaPair p live respond sp vm pair r m t → Clear sp pair 48)
    (first : ParseInput p live m sp (r 27) e.script e.cap sig)
    (image : BuildWitness.Image p live m sp) (runtime : LongRuntime p live respond sp r m)
    (short : sig.length ≤ 10000) (long : 10000 < pk.length) (bound : pk.length < 2 ^ 63) :
    RejectedLong p live respond sp r m (scriptCheck flags coins i tx) := by
  subst right
  rw [Spend.scriptCheck_tooLong flags ordered selected spent (.inr long)]
  have outside : OutsideHash p live m sp r := fun _ candidate => by
    have h := congrArg BitVec.toNat (size.symm.trans candidate)
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    change _ = 23 at h
    omega
  obtain ⟨vm, pair, ⟨pc, rs, heap⟩, path, start⟩ := enterOutside env e
    (.inr (by rw [size]; exact longWord long bound)) clean push outside stack guard room objects
  have array := apart vm pair _ path
  obtain ⟨addr, top, g, ptr, idx, _, alloc, _, unlock, lock, pairSlot, _, saved, kept⟩ := start
  dsimp only at addr top g ptr idx unlock lock pairSlot saved kept
  subst pc
  have read := alloc.1.2.1
  have left : Clear sp pair 24 := by
    simpa using array.field (off := 0) (j := 24) (by decide)
  have right : Clear sp (pair + 24) 24 := array.field (by decide)
  obtain ⟨⟨pc, cur, mid⟩, run, dest, rsp, thread, _, next, inc, _, done⟩ :=
    first.step (i := 0) parser env kept short (by simpa using read.field 0 24 (by decide))
      alloc.2.2.1 left.1 unlock saved pairSlot top g ptr idx (by decide)
  dsimp only at dest rsp thread next inc done
  subst pc
  have header := done.slice right lock
  rw [size] at header
  exact refuseLong (path.append run) env image runtime stack even (done.preserved free kept)
    (by simpa using (done.spills saved).link) (read.field 24 24 (by decide))
    (Spend.rvSlot (n := 8) read alloc.2.2.1 (by decide) (by decide) (by decide)).1 header rsp
    thread next inc (by decide : 1 < 2) long bound

end BtcLean.Impl.ISA.RV64.NewEngine
