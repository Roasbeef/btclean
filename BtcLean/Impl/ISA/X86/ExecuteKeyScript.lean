import BtcLean.Impl.ISA.X86.ExecuteCheckSigBack
import BtcLean.Impl.ISA.X86.ExecuteKeyOutcome
import BtcLean.Impl.ISA.X86.ExecuteSwitchSequence
import BtcLean.Impl.ISA.X86.ExecuteTopCheck
import BtcLean.Impl.ISA.X86.Responds

/-!
  # btcd's x86-64 Execute runs a key script

  The unlocking script is a sequence of data pushes. The locking script pushes a
  key and runs OP_CHECKSIG. The opcode itself is an assumption here: it has to
  return the answer of the Script rule.

  Checked claims:
  * The opcode starts with the key and the last unlocking item on top.
  * After the opcode, every run of Execute returns to its caller with the same
    answer.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs vm pair script sigSize sigCap main alt ra : Word} {pk bytes : List UInt8} {d : Nat}
  {key sig : Script.Token} {prior : List Script.Token} {s t u w v : State} {flags : Script.Flags}
  {answer : Except Script.ScriptError Bool} {sigBytes : List UInt8}

/-- After the final Boolean pop, the caller gets nil for true and an error value
for false. -/
theorem ObservedAt.returned {bit : Bool} {during : Word → Prop}
    (obs : ObservedAt live m old fs vm (r 5) ra (r 14) (if bit then 1 else 0) d v)
    (reject : ObservedAt live m old fs vm (r 5) ra (r 14) 0 d v →
      ∃ last, RejectLive live last old vm ∧ Runtime p respond last v)
    (via : ViaConversion p during respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46 t v)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk)
    (clear : Clear old vm 440) (free : StackClear live old)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47) :
    Served p (Responds respond)
      (KeyReturned live m old fs vm (r 5) ra (r 14) d flags sigBytes (.ok bit)) t := by
  have read := region ctx.access.layout.read env.read
  cases bit with
  | true =>
    obtain ⟨before, last, tail, -, step, accepted⟩ := obs.finish images checks read link
    exact Responds.conversion via (.code (tail.tail step) (.done accepted))
  | false =>
    obtain ⟨keep, protect, response⟩ := reject obs
    obtain ⟨u, box, result⟩ :=
      obs.box checks drop read (region ctx.access.layout.write env.write) free clear
        protect response
    obtain ⟨before, last, tail, -, step, rejected⟩ := result.finish images drop checks read link
    exact Responds.conversion via (Responds.conversion (box.append tail)
      (.code (.tail .refl step) (.done rejected)))

/-- When the opcode has returned, every run of Execute reaches the caller with
the answer of the opcode. -/
theorem CheckSigReturned.served
    (done : CheckSigReturned p live old fs vm main (r 14) d flags sigBytes answer v.mem t)
    (path : CheckSigPath p live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk key.byteSize
      (r 1).toNat (d + 2) 0 1 w v)
    (lock : Spend.KeyScript pk key) (clean : CleanOff w.mem vm)
    (plain : readLE w.mem (vm + 82) 1 = 0 ∧ readLE w.mem (vm + 392) 8 = 0)
    (closes : ∀ bit, answer = .ok bit → Closes p live respond m old fs vm main (r 5) ra (r 14) d t)
    (h : Success p live old fs vm pair m r script sigSize sigCap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (ctx : ParseInput p live m old (r 14) (r 0) (r 1) pk) (code : DispatchImages p live old m)
    (clear : Clear old vm 440) (free : StackClear live old)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47) (depth : d + 1 ≤ 1000) :
    Served p (Responds respond)
      (KeyReturned live m old fs vm (r 5) ra (r 14) d flags sigBytes answer) t := by
  have small := lock.length_le
  obtain ⟨pc, top, thread, tls, lo, hi, callers, result⟩ := done
  have back := path.resumed callers (separate clear) (by have := lock.size; omega)
  rw [lock.size] at back
  cases answer with
  | error _ =>
    obtain ⟨tag, fault⟩ := result
    obtain ⟨_, u, leave, pc, sp, bp, g, seg, tag', value, mem⟩ :=
      back.fail pc top ⟨thread, tls⟩ tag env images ctx code link
    refine .code leave (.done ⟨pc, sp.trans ?_, bp, g, seg, tag', ?_, ?_⟩)
    · rw [child, BitVec.add_assoc]
      rfl
    · rw [value, mem]
      exact fault
    · rw [mem]
      exact back.kept
  | ok bit =>
    obtain ⟨nil, header, buf, cap, slice, item⟩ := result
    obtain ⟨during, regions, held, runtime, reject⟩ := closes bit rfl
    have arrival := back.drop pc top ⟨thread, tls⟩ ⟨lo, hi⟩ nil header (returnedFrame h).engine
      env images ctx code depth
    have first : readLE t.mem (StackPush.slot main d + 0) 8 = buf := by simpa using slice.1
    have second : readLE t.mem (StackPush.slot main d + 8) 8 = word (verdictItem bit).length :=
      slice.2.1
    have size : (word (verdictItem bit).length).toNat = (verdictItem bit).length := by
      cases bit <;> rfl
    rw [first, second, size] at held
    have data : PushData live m old vm main buf (word (verdictItem bit).length) cap 1 d t.mem :=
      ⟨⟨back.context.1, back.context.2.1, back.control.2.1.trans plain.1,
        back.control.2.2.trans plain.2, back.context.2.2.2.2.1⟩,
        by rw [CleanOff, back.control.1]; exact clean, header, slice, back.kept⟩
    obtain ⟨v, via, obs⟩ := data.observe (by omega) { item with held := held } back.saved .refl
      arrival h env images image ctx clear free outside drop checks regions runtime
    rw [verdictItem_bool] at obs
    exact obs.returned (reject v via) via env images ctx clear free drop checks link

/-- What Execute has established when it calls opcodeCheckSig. The two operands
are the top items, and the fixed fields of the engine have the values of the
constructor. -/
def KeyCall (p : Permissions) (live : Word → Prop) (m : Memory)
    (old fs vm pair main ra script sigCap : Word) (r : Nat → Word) (bytes pk : List UInt8)
    (pos d : Nat) (sig key : Script.Token) (built : Memory) (w v : State) : Prop :=
  CheckSigPath p live m old fs vm main (r 5) ra (r 14) (r 0) 1 pk key.byteSize (r 1).toNat
    (d + 2) 0 1 w v ∧
  PushItem p v.mem main (r 0) pk.length 0 (r 1).toNat (d + 1) key ∧
  PushItem p v.mem main script bytes.length pos sigCap.toNat d sig ∧
  Locked vm pair built v.mem

/-- The runtime calls of Execute for a key script, and the runs of the opcode.
The first call happens at the switch to the locking script. -/
def KeyRuns (p : Permissions) (live : Word → Prop) (respond : State → Option State) (m : Memory)
    (old fs vm pair main ra script sigCap : Word) (r : Nat → Word) (bytes pk : List UInt8)
    (pos d : Nat) (flags : Script.Flags) (answer : Except Script.ScriptError Bool)
    (sig key : Script.Token) (s : State) : Prop :=
  ∃ protect, SwitchLive live protect old vm pair main ∧ Span protect main (24 * (d + 1)) ∧
    Runtime p respond protect (invoke s ra) ∧
    ∀ u w v, ViaConversion p protect respond (btcdAMD64DropNBase + 76) 28 0xad7d6f 46
        (invoke s ra) u → CheckedTrace p u v →
      KeyCall p live m old fs vm pair main ra script sigCap r bytes pk pos d sig key s.mem w v →
      Served p (Responds respond) (fun t =>
        CheckSigReturned p live old fs vm main (r 14) d flags sig.data answer v.mem t ∧
        ∀ bit, answer = .ok bit → Closes p live respond m old fs vm main (r 5) ra (r 14) d t) v

/-- Every run of Execute on a returned engine reaches the caller with the
answer of the opcode. -/
theorem execute_served
    (ret : Returned p live respond old fs vm pair main alt r f m script (word bytes.length)
      sigCap s)
    (env : Setup p live old m) (images : Images p live old m)
    (image : ParserImage p live m old (r 14))
    (first : ParseInput p live m old (r 14) script sigCap bytes)
    (second : ParseInput p live m old (r 14) (r 0) (r 1) pk) (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (outside : DisjointRead main (24 * 1003) (child old) 440)
    (deep : DupFrame p live old vm main 1003)
    (gap : DisjointRead (dupBase (child old)) 148 pair 48)
    (drop : DropImages p live old m) (checks : CheckImages p live old m)
    (link : ra.toNat < 2 ^ 47)
    (clean : (((r 8).truncate 32).zeroExtend 64).getLsbD 5 = false)
    (unlock : Spend.InitialPushSequence bytes (prior ++ [sig])) (lock : Spend.KeyScript pk key)
    (bound : bytes.length ≤ 10000) (depth : prior.length + 2 ≤ 1000)
    (length : r 3 = word pk.length)
    (runs : KeyRuns p live respond m old fs vm pair main ra script sigCap r bytes pk
      (pushWidth prior) prior.length flags answer sig key s) :
    Served p (Responds respond) (KeyReturned live m old fs vm (r 5) ra (r 14) prior.length flags
      sig.data answer) (invoke s ra) := by
  have positive : 0 < bytes.length := by
    refine List.length_pos_iff.mpr fun nil => ?_
    exact absurd (unlock.nil_iff.mp nil) (by simp)
  have filled : 0 < pk.length := by have := lock.size; omega
  have ne : r 3 ≠ 0 := by
    have small := lock.length_le
    rw [length]
    intro zero
    have := congrArg BitVec.toNat zero
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    have none : (0 : Word).toNat = 0 := rfl
    omega
  have count : (prior ++ [sig]).length = prior.length + 1 := by simp
  obtain ⟨protect, regions, occupied, runtime, runs⟩ := runs
  obtain ⟨u, via, ready, plain, off, sep, items, fields⟩ :=
    executeInitialSwitchHolding (ra := ra) ret env images image first second code stack free apart
      outside drop regions (by rw [count]; exact occupied) runtime clean positive bound unlock
      (by omega) length ne filled lock.1
  obtain ⟨clear, headers⟩ := objectsClear ret apart
  obtain ⟨-, -, -, -, success⟩ := ret
  rw [count] at ready
  obtain ⟨w, v, trace, control, path, keyItem, earlier, locked⟩ :=
    ready.keyCheckSig ⟨fields, sep⟩ lock success env images image second code free clear headers
      outside deep gap (by omega)
  have entry := path.choose_spec.choose_spec.2.2.2.2
  have reached : CheckedTrace p w v := by
    obtain ⟨_, _, read, run, -, tail, -⟩ := path
    exact read.trace.trans (run.trans tail)
  have sigItem := (items prior.length (by simp)).keep first ready.kept entry.kept
    fun off n fits => earlier off n (by omega)
  refine Responds.conversion via (.code (trace.trans reached) ((runs u w v via
    (trace.trans reached) ⟨path, keyItem, by simpa using sigItem, locked⟩).bind
      fun t done => done.1.served path lock ?_ ?_ done.2 success env images image second code clear
        free outside drop checks link (by omega)))
  · rw [CleanOff, control.1]
    exact off
  · exact ⟨control.2.1.trans plain.2.2.1, control.2.2.trans plain.2.2.2.1⟩

end BtcLean.Impl.ISA.X86.Execute
