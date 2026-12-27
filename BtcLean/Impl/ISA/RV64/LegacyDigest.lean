import BtcLean.Impl.ISA.RV64.LegacyFinish
import BtcLean.Impl.ISA.Spend.SigningHash

/-!
  # The legacy signature hash of btcd on RV64

  This joins the steps of calcSignatureHash into one run. The script code, the
  transaction, the input and the hash type are arbitrary, and so are all
  addresses.

  Checked claims:
  * Every run from the entry returns the legacy signature hash as the Script
    interpreter defines it. The script code must parse, because btcd and
    Bitcoin Core differ on a separator before a truncated push.
  * The runtime calls, the transaction copy and the double hash are library
    calls with stated contracts.
-/

namespace BtcLean.Impl.ISA.RV64.Legacy

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Spend.Signing
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.Spend (Parses)
open BtcLean.Impl.ISA.Spend.TxRead (count)
open BtcLean.Script.Sighash BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {S : Digest.Service} {c : Call}
  {code : List UInt8} {method : UInt8} {m heap : Memory} {x : Word} {size cost bound : Nat}
  {s t : State} {tx : TxBody} {hash : Hash256}

/-- A larger bound on the heap use also holds. -/
theorem Answer.more (done : Answer p H c hash cost m t) (le : cost ≤ bound) :
    Answer p H c hash bound m t :=
  { done with grown := ⟨done.grown.live, by have := done.grown.room; omega⟩ }

/-- The SIGHASH_SINGLE case without an output. -/
private theorem Begun.single (begun : Begun p H S c code method m s)
    (env : Env p H S c code m) (frame : Frame p H S c code.length)
    (missing : isSingle method.toUInt32 = true ∧ count m (c.tx + 32) ≤ c.index)
    (room : H.charge 32 ≤ H.room m) (make : Creates p lib H) :
    Served p lib (Answer p H c one (H.charge 32) m) s := by
  have here := env.after frame begun.calm
  have mem (t) (h : t ∈ [(btcdRV64CalcSignatureHashBase, btcdRV64CalcSignatureHash),
      (btcdRV64NewObjectTrampolineBase, btcdRV64NewObjectTrampoline),
      (btcdRV64NewObjectBase, btcdRV64NewObject)]) : t ∈ texts :=
    List.mem_append_left _ (List.mem_append_left _ h)
  have main := mem _ (.head _)
  have jump := mem _ (.tail _ (.head _))
  have body := mem _ (.tail _ (.tail _ (.head _)))
  have type : (btcdRV64SingleTypeBase, btcdRV64SingleType) ∈ types := .tail _ (.head _)
  have site : ObjectSite p s.mem := ⟨(here.loaded _ main).2, frame.code _ main,
    (here.loaded _ jump).2, frame.code _ jump, (here.loaded _ body).2,
    (here.types _ type).2, (here.types _ type).1.mono fun _ h => h.read⟩
  have pc := begun.pc
  rw [ite_eq_left missing] at pc
  have enough : H.charge 32 ≤ H.room s.mem := by
    have := begun.calm.grown.room
    omega
  refine make.enter site true (by simpa using pc) enough fun u at_ reply => ?_
  have sp := reply.stack.trans begun.stack
  have kept := reply.kept
  rw [begun.stack] at kept
  have step : Calm H S c (H.charge 32) s.mem u.mem :=
    ⟨reply.grown, fun x safe _ => kept x safe, fun i hi => kept _ (here.area.2 _ (by omega))⟩
  have last := here.after frame step
  have slots := begun.slots.after fun i hi _ => kept _ (here.area.2 i hi)
  have text := frame.code _ main
  have read : Span p.readable c.sp 296 := by
    simpa [word] using frame.high (off := 0) (n := 296) frame.read (by decide)
  have link : DataAccess p.readable c.sp 8 := by
    simpa using Spend.rvSlot (off := 0) (n := 8) read frame.aligned (by decide) (by decide)
      (by decide)
  have stack : Span (H.live s.mem) c.sp 296 := here.area.mono fun _ safe => safe.live
  have gap := GoHeap.free_apart reply.fresh stack
  have first : Span p.writable (u.regs 10) 1 :=
    ⟨by have := reply.write.1; omega, fun i hi => reply.write.2 i (by omega)⟩
  have exit := singleReturn (r := u.regs) (m := u.mem) (last.loaded _ main).2 text
    (Deletion.codeApart first text.2) ⟨Nat.mod_one _, first⟩
    (by rw [sp]; exact link) (by
      rw [sp]
      intro i hi
      have := gap i (by omega)
      omega) (by rw [sp]; exact slots.link) frame.even
  rw [← show u.pc = btcdRV64CalcSignatureHashBase + 96 from at_] at exit
  obtain ⟨_, v, path, _, jump, vpc, vm, vsp, vg, v10, v11, v12⟩ := exit
  refine .code (path.tail jump) (.done ?_)
  have done := answer (t := v) (out := u.regs 10) (hash := one) step frame here reply.fresh
    reply.live reply.read
    (by rw [vm]; exact .store (off := 0) (List.mem_singleton_self _) (by decide)
          (BitVec.add_zero _).symm _ _)
    (by rw [vm]; exact one_stored reply.zero)
    ⟨vpc, by rw [vsp, sp], vg.trans (reply.thread.trans begun.thread), v10, v11, v12⟩
  exact (done.after begun.calm frame env.area.1).more (by omega)

/-- The edits write none of the saved words. -/
private theorem Ready.slots_after {ptr len cap : Word} {b : Spend.CopyBlocks}
    (ready : Ready p H S c method ptr len cap m b s)
    (signed : Signed (c.copy b m) s.mem c.index ptr len c.thread method t) :
    Slots c method t.mem := by
  refine ready.slots.after fun i hi off => signed.writes _ fun r mem => ?_
  simp only [Copy.edits, List.mem_cons] at mem
  rcases mem with rfl | rfl | mem
  · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.reduceToNat]
    omega
  · simp only [Call.copy, word, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat,
      BitVec.reduceToNat]
    omega
  exact ready.place.frame r mem _ hi

/-- What one call takes from the heap at most: a buffer for the filtered
script, the transaction copy, the result and the hash call. -/
def callCost (H : GoHeap) (S : Digest.Service) (size : Nat) (m : Memory) (tx : Word) : Nat :=
  H.charge size + (Clone.cost H m tx + (H.charge 32 + S.fee))

/-- Every run of calcSignatureHash returns the legacy signature hash. -/
theorem calcSignatureHash_run (entry : Entry c code method s) (env : Env p H S c code s.mem)
    (frame : Frame p H S c code.length) (parses : Parses code)
    (valid : c.index < count s.mem (c.tx + 8))
    (room : callCost H S code.length s.mem c.tx ≤ H.room s.mem)
    (moves : Moves p lib) (alloc : Allocates p lib H) (make : Creates p lib H)
    (copies : Clone.Copies p lib H) (hashes : Digest.Hashes p lib H S) :
    Served p lib (Answer p H c
      (legacyBody code (Spend.TxRead.body s.mem c.tx) c.index method.toUInt32)
      (callCost H S code.length s.mem c.tx) s.mem) s := by
  unfold callCost at room ⊢
  refine Served.block (entry.begin env frame valid) fun t begun => ?_
  by_cases missing : isSingle method.toUInt32 = true ∧ count s.mem (c.tx + 32) ≤ c.index
  · refine (begun.single env frame missing (by omega) make).mono fun u done => ?_
    rw [one_hash missing.1 (by rw [Spend.TxRead.body_outputs]; exact missing.2)]
    exact done.more (by omega)
  refine (begun.filter env frame parses missing (by omega) moves alloc).bind fun u done => ?_
  have here := env.after frame done.calm
  have cost := env.cost_after done.calm
  have left := done.calm.grown.room
  refine (done.copy here frame (by omega) copies).bind fun v ⟨m, b, step, ready⟩ => ?_
  have total := done.calm.trans step
  have start := env.after frame total
  have counts := env.count_after total
  have small := frame.small
  have src : Source p H S c code method (u.regs 10) m := {
    env := start
    bytes := fun i hi => (step.byte (done.own.2 i hi)).trans (done.bytes i hi)
    own := done.own.mono fun _ h => h.after step
    short := done.short.trans_lt small
    valid := by rw [counts.1]; exact valid
    regular := by rw [counts.2]; exact missing }
  have enough : (word (removeCodeSeparators code).length).toNat ≤ (u.regs 12).toNat ∧
      (u.regs 12).toNat < 2 ^ 63 := by
    rw [word_small (src.short.trans (by decide))]
    exact done.full
  refine Served.block (edits_run ready.place ready.fixed ready.head src.valid src.regular
    enough ready.start) fun w signed => ?_
  have edited := ready.edited frame signed
  have now := start.after frame edited
  have work := ready.work src frame signed
  have less := total.grown.room
  have spent := edited.grown.room
  rw [env.cost_after total] at edited spent
  refine (hashing now frame work (ready.slots_after signed) signed.pc signed.stack signed.thread
    (by omega) make).bind fun y ⟨out, hash⟩ => ?_
  have rest := hash.calm.grown.room
  refine (hash.finish now frame (by omega) hashes).mono fun z answer => ?_
  have final := (answer.after edited frame env.area.1).after total frame env.area.1
  have value := signed_hash (index := c.index) (hashType := method.toUInt32)
    (body := Spend.TxRead.body m c.tx) parses (src.short.trans (by decide))
    (by rw [Spend.TxRead.body_inputs]; exact src.valid)
    (by rw [Spend.TxRead.body_outputs]; exact src.regular)
  rw [Source.script, value, env.body total] at final
  exact final.more (by omega)

end BtcLean.Impl.ISA.RV64.Legacy
