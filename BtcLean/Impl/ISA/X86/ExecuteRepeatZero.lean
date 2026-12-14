import BtcLean.Impl.ISA.X86.ExecuteRepeatData

/-!
  # The second x86-64 tokenizer call after an initial OP_0

  With an empty scriptSig and a bounded locking script of width-one
  opcodes, an initial OP_0 pushes a nil slice. If any opcode remains,
  the first Step returns false and nil and the loop calls Step again.

  Checked claims:
  * From the public Execute entry on the returned engine, checked
    instructions reach the embedded Next at cursor one.
  * The first stack element, selected script and caller saves survive.
    The opcode index is one and the tokenizer ordinal is still zero.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (ScriptView signed32)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s t : State} {f : Flags} {pk : List UInt8}
  {respond : State → Option State}

/-- The first nil slice passes the stack limit. Step returns false
and the execution loop enters the same tokenizer a second time. -/
theorem AfterZero.repeatNext (req : AfterZero live m s.mem old fs vm main (r 5) ra (r 14) t)
    (h : Success p live old fs vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (clear : Clear old vm 440) (item : DisjointRead main 24 (child old) 440)
    (free : StackClear live old) (size : r 3 = word pk.length)
    (more : 1 < pk.length) (limit : pk.length ≤ 10000) :
    CheckedArrives p t (ToNext (repeatCall (afterZero s.mem (child old) vm main (r 5) ra)
      (child old) vm 0) (child old) fs vm (r 14)) := by
  obtain ⟨pc, rs, flags, out, tls⟩ := t
  obtain ⟨addr, top, base, thread, seg, lo, hi, nil, _, mem, header, _, kept⟩ := req
  dsimp only at addr top base thread seg lo hi nil mem header kept
  subst pc out tls
  have data := returnedFrame h
  have layout := ctx.access.layout
  have method := images.method.after kept
  have one : readLE (afterZero s.mem (child old) vm main (r 5) ra) (vm + 296) 8 = 1 := by
    simpa [BitVec.add_assoc] using header.2.1
  obtain ⟨idx, alt, _⟩ := afterZero_counts h clear ra
  obtain ⟨initial, ⟨pc, a, fl, heap, tls⟩, run, ready, stack, bp, g, segment, l, u,
    receiver, same⟩ :=
    stackLimit (f := flags) (fs := fs) method.1 method.2.1 (region layout.read env.read)
      data.engine.1.2.1 top nil (afterZero_receiver clear item s.mem (r 5) ra) one alt
  dsimp only at ready stack bp g segment l u receiver same
  subst pc heap tls
  obtain ⟨cursor, len, err⟩ := tokenMemory_token h clear ra 0
  have plain := afterZero_plain h clear ra
  have loop := images.loop.after kept
  have saved := afterZero_saved (separate clear) item s.mem (r 5) ra
  have token := (afterZero_engine h clear (by decide) (by decide) ra).trans cursor
  have signed := (congrArg signed32 token).trans (by decide : signed32 1 = (1 : Nat))
  have frame := region layout.write env.write
  obtain ⟨_, v, path, done⟩ :=
    Execute.repeatNext (f := fl) (fs := fs) method.1 method.2.1 (data.engine.apart method.2.2.1)
      (separate (free _ _ images.method.2.2.1 images.method.2.2.2))
      loop.1 loop.2.1 (data.engine.apart loop.2.2.1) data.engine.1.2.1 data.engine.2.1
      (region layout.read env.read) frame (separate clear) saved stack receiver
      (l.trans lo) (u.trans hi) idx
      ((afterZero_engine h clear (by decide) (by decide) ra).trans err) signed
      ((afterZero_engine h clear (by decide) (by decide) ra).trans (len.trans size))
      more limit plain.1 plain.2.1 (.inr rfl) (by rw [g, thread]; exact ctx.access.guard)
      (by rw [g, thread]; exact separate (free _ _ ctx.guard ctx.apart))
      (by rw [g, thread]; exact data.engine.apart ctx.guard)
      (by rw [g, thread, kept _ _ ctx.guard ctx.apart]; exact enough frame ctx.room (by decide))
  rw [g, thread] at done
  exact ⟨initial, v, run.trans path, done⟩

/-- For a bounded width-one locking script with an initial OP_0 and
at least one remaining byte, public Execute on the constructed engine
reaches Next again at cursor one with the nil slice still on the stack. -/
theorem repeatAfterZero (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) pk)
    (code : DispatchImages p live old m)
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (item : DisjointRead main 24 (child old) 440)
    (size : r 3 = word pk.length) (more : 1 < pk.length) (limit : pk.length ≤ 10000)
    (zero : pk[0]'(by omega) = 0) (ra : Word) :
    CheckedArrives p (invoke s ra) (fun t =>
      ToNext (repeatCall (afterZero s.mem (child old) vm main (r 5) ra)
        (child old) vm 0) (child old) fs vm (r 14) t ∧
      StepData live m old vm main (r 5) ra 0 0 0 1 t.mem ∧
        ScriptView t.mem (vm + 176) (r 0) pk 1 ∧
        readLE t.mem (vm + 192) 8 = r 1 ∧ (readLE t.mem (vm + 208) 4).truncate 32 = 0 ∧
        readLE t.mem (vm + 248) 8 = 0 ∧ readLE t.mem (vm + 160) 8 = 1 ∧
        readLE t.mem (child old + 360) 8 = vm + 176 ∧
        readLE t.mem (child old + 120) 8 = SpendImages.btcdAMD64EngineStepBase + 165) := by
  obtain ⟨initial, t, run, req⟩ := firstZero ret env images ctx code stack free apart item
    size (by omega) limit zero ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, step, next⟩ := req.repeatNext success env images ctx clear item free size more limit
  refine ⟨initial, u, run.trans step, next, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, mem⟩ := next
  rw [mem]
  exact repeatZero_data success ctx clear free item size ra

end BtcLean.Impl.ISA.X86.Execute
