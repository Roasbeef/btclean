import BtcLean.Impl.ISA.X86.EngineLongScript
import BtcLean.Impl.ISA.X86.EngineLoopStart

/-!
  # The x86-64 constructor refuses every bad script

  A script is good if it has at most 10,000 bytes and all its pushes are complete.

  Checked claims:
  * If the input script has an incomplete push, then NewEngine returns the error of the parser.
  * It does the same for the output script, if the input script is good.
  * So NewEngine returns no engine if one of the two scripts is not good.
-/

namespace BtcLean.Impl.ISA.X86.NewEngine

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live protect : Word → Prop} {respond : State → Option State}
  {m : Memory} {r : Nat → Word} {f : Flags} {sp fs script cap vm pair : Word} {s : State}
  {sig pk : List UInt8} {model : Memory → Prop}

/-- A script that btcd can run. -/
def Good (bytes : List UInt8) : Prop := bytes.length ≤ 10000 ∧ Spend.Parses bytes

/-- When the loop starts with an incomplete push in the input script, NewEngine refuses the
spend. -/
theorem AtLoopWith.first_broken (env : Setup p live sp m) (image : ParserImage p live m sp (r 14))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp fs r f m)
    (via : ViaPair p live respond sp fs vm pair r f m s)
    (start : AtLoopWith model p live sp fs vm pair m r script (word sig.length) cap s)
    (first : InvalidInput p live m sp (r 14) script cap sig) (few : sig.length ≤ 10000)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RejectedParse p live protect respond sp fs r f m script sig false := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, base, g, seg, low, high, ptr, idx, -, alloc, -, unlock, -, -, -, saved,
    kept⟩ := start
  dsimp only at addr top base g seg low high ptr idx unlock saved kept
  subst pc tls
  have both : UserSpan p.readable pair 48 := alloc.1.2.1
  have loaded := (env.after kept).engine
  obtain ⟨_, t, call, req⟩ :=
    requestParse (i := 0) (f := fl) (fs := fs) loaded.1 loaded.2.1 loaded.2.2.2 env.write
      (by simpa using both.field 0 24 (by decide))
      (fun j hj => alloc.2.2.2.flip j (by omega)) unlock top base low high ptr idx (by decide) few
  rw [g] at req
  exact first.run image err env responses kept few saved stack canonical (via.append call) req

/-- When the loop starts with a good input script and an incomplete push in the output script,
NewEngine refuses the spend. -/
theorem AtLoopWith.second_broken (env : Setup p live sp m) (image : ParserImage p live m sp (r 14))
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp fs r f m)
    (free : StackClearAt true live sp) (array : ClearAt true sp pair 48)
    (via : ViaPair p live respond sp fs vm pair r f m s)
    (start : AtLoopWith model p live sp fs vm pair m r script (word sig.length) cap s)
    (first : ParseInput p live m sp (r 14) script cap sig) (few : sig.length ≤ 10000)
    (second : InvalidInput p live m sp (r 14) (r 0) (r 1) pk) (size : r 3 = word pk.length)
    (fits : pk.length ≤ 10000) (stack : r 4 = sp + 200)
    (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47) :
    RejectedParse p live protect respond sp fs r f m (r 0) pk false := by
  obtain ⟨pc, rs, fl, heap, tls⟩ := s
  obtain ⟨addr, top, rbp, g, seg, low, high, ptr, idx, -, alloc, -, unlock, lock, pairSlot, -,
    saved, kept⟩ := start
  dsimp only at addr top rbp g seg low high ptr idx unlock lock pairSlot saved kept
  subst pc tls
  have read : UserSpan p.readable pair 48 := alloc.1.2.1
  have left : ClearAt true sp pair 24 := by
    simpa using array.field (off := 0) (j := 24) (by decide)
  have right : ClearAt true sp (pair + 24) 24 := ClearAt.field array (by decide)
  obtain ⟨_, ⟨pc, cur, flags, mid, tls⟩, run, dest, rsp, base, thread, segment, l, h, -, next, inc,
    -, done⟩ :=
    first.step (i := 0) (f := fl) (fs := fs) image env kept few
      (by simpa using read.field 0 24 (by decide)) left.clear.1 unlock saved pairSlot
      top rbp g low high ptr idx (by decide)
  dsimp only at dest rsp base thread segment l h next inc done
  subst pc tls
  have keep := done.preserved free kept
  have header := done.slice right lock
  rw [size] at header
  have loaded := (env.after keep).engine
  obtain ⟨_, t, call, req⟩ :=
    requestParse (i := 1) (f := flags) (fs := fs) loaded.1 loaded.2.1 loaded.2.2.2 env.write
      (read.field 24 24 (by decide)) right.clear.1 header rsp base l h next inc (by decide) fits
  rw [thread] at req
  exact second.run image err env responses keep fits (done.spills saved) stack canonical
    (via.append (run.trans call)) req

/-- NewEngine refuses a spend because one of the scripts is too long or has an incomplete
push. -/
def RejectedScript (p : Permissions) (live protect : Word → Prop) (respond : State → Option State)
    (sp fs : Word) (r : Nat → Word) (f : Flags) (m : Memory) (verdict : Bool) : Prop :=
  RejectedLong p live respond sp fs r f m verdict ∨
    ∃ data bytes, RejectedParse p live protect respond sp fs r f m data bytes verdict

/-- From the start of its loop, NewEngine refuses every pair of scripts that are not both
good. -/
theorem Starts.refuse (start : Starts p live respond sp fs r f m script (word sig.length) cap)
    (env : Setup p live sp m) (image : ParserImage p live m sp (r 14))
    (box : Loaded live sp m btcdAMD64ConvTBase btcdAMD64ConvT
      (UserSpan p.executable btcdAMD64ConvTBase btcdAMD64ConvT.size))
    (table : Loaded live sp m btcdAMD64ErrorITabBase btcdAMD64ErrorITab
      (UserSpan p.readable btcdAMD64ErrorITabBase btcdAMD64ErrorITab.size))
    (runtime : LongRuntime p live respond sp fs r f m)
    (err : ErrorImage p live protect m sp)
    (responses : ErrorResponses p live protect respond sp fs r f m)
    (free : StackClearAt true live sp)
    (array : ∀ vm pair t, ViaPair p live respond sp fs vm pair r f m t → ClearAt true sp pair 48)
    (first : ScriptInput p live m sp (r 14) script cap sig)
    (second : ScriptInput p live m sp (r 14) (r 0) (r 1) pk) (size : r 3 = word pk.length)
    (stack : r 4 = sp + 200) (canonical : (readLE m (r 4) 8).toNat < 2 ^ 47)
    (bad : ¬(Good sig ∧ Good pk)) :
    RejectedScript p live protect respond sp fs r f m false := by
  obtain ⟨vm, pair, s, via, loop⟩ := start
  have fits₁ := first.small
  have fits₂ := second.small
  by_cases long : sig.length ≤ 10000
  swap
  · exact .inl (loop.first_long env box table runtime via (by omega) (by omega) stack canonical)
  by_cases parses : Spend.Parses sig
  swap
  · exact .inr ⟨_, _, loop.first_broken env image err responses via (first.broken parses) long stack
      canonical⟩
  have apart := array vm pair s via
  by_cases long' : pk.length ≤ 10000
  swap
  · exact .inl (loop.second_long env box table runtime image free apart via (first.parsed parses)
      long size (by omega) (by omega) stack canonical)
  exact .inr ⟨_, _, loop.second_broken env image err responses free apart via (first.parsed parses)
    long (second.broken fun parses' => bad ⟨⟨long, parses⟩, long', parses'⟩) size long' stack
    canonical⟩

end BtcLean.Impl.ISA.X86.NewEngine
