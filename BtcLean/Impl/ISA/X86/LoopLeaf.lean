import BtcLean.Impl.ISA.X86.LoopInline

/-!
  # The opcode blocks of btcd's x86-64 dispatcher that call one function

  Such a block moves the arguments into their registers, calls the function of
  the opcode, removes the frame and returns. The dispatcher then meets the
  contract of the opcode if the function meets it.

  Checked claims:
  * The function gets the contract of its opcode below the frame of the
    dispatcher and the return address.
  * The result of the function is the result of the dispatcher.
-/

namespace BtcLean.Impl.ISA.X86.Loop

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (record word)

variable {j : Job} {lib : Library} {op : UInt8} {off site back n : Nat} {fn ret : Word}
  {args : Args} {err : (Nat → Word) → Word} {v : Visit} {s t u : State}

/-- The code of the dispatcher at any time after its entry. -/
theorem kept_code (known : ∀ I m, j.extra I m → Dispatches j.p I m) {k : Nat} {heap : Memory}
    {out : Except BtcLean.Script.ScriptError BtcLean.Script.ExecState} {w : Word}
    (given : Given (j.under k) v s.mem) (done : After (j.under k) v s.mem out w heap) :
    Dispatches j.p v.I heap :=
  known _ _ (j.steady _ _ _ heap given.extra fun x mem =>
    ⟨mem, (given.holds.inputs (J := v.I) given.frame given.area.2.ge done.1 x mem).2⟩)

/-- The dispatcher calls a function from its frame, and the function does what
the opcode needs in this state. -/
theorem call_here (given : Given (j.under 112) v s.mem) (user : Canonical j.p)
    (enters : Enters fn ret (v.a.sp - word 104) v.g s.mem t) (low : ret.toNat < 2 ^ 47)
    (pass : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs)
    (run : Entered j (v.lower 112) fn args t → Served j.p lib (fun u => Back t u ∧
      After j (v.lower 112) t.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (err u.regs)
        u.mem) t) :
    Served j.p lib (fun u => Runs ret (v.a.sp - word 104) v.g u ∧
      After (j.under 112) v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (err u.regs)
        u.mem) t := by
  have deep : j.need + 112 ≤ v.a.depth := given.area.1
  have top := given.area.2
  have down : v.a.sp - word 104 - 8 = v.a.sp - word 112 := BitVec.sub_sub _ _ _
  have writes : Changes [(v.a.sp - word 112, 112), slots v.a.sp] s.mem t.mem := by
    rw [enters.2, down]
    exact .store (off := 0) (List.mem_cons_self) (by decide) (BitVec.add_zero _).symm _ _
  have lower := given.lower (area_writes given.frame.held (by omega) (by omega) writes) rfl
  have link : readLE t.mem (v.a.sp - word 112) 8 = ret := by
    rw [enters.2, down]
    exact Scan.read_eight _ _ _
  refine (run {
    run := by
      have := enters.1
      rwa [down] at this
    canonical := by
      change (readLE t.mem (v.a.sp - word 112) 8).toNat < _
      rwa [link]
    user := user
    args := pass
    given := lower }).mono fun u ⟨back, done⟩ =>
      ⟨enters.back back, After.raise given (by decide) writes done⟩

/-- The dispatcher calls the function of the opcode from its frame. -/
theorem call_runs (given : Given (j.under 112) v s.mem) (user : Canonical j.p)
    (enters : Enters fn ret (v.a.sp - word 104) v.g s.mem t) (low : ret.toNat < 2 ^ 47)
    (pass : args j.pl.vm (record btcdAMD64OpcodesBase v.op) v.data t.regs)
    (run : Leaves j lib fn args v.op err) :
    Served j.p lib (fun u => Runs ret (v.a.sp - word 104) v.g u ∧
      After (j.under 112) v s.mem (opcodeRule j.ctx v.op v.data.bytes v.next v.st) (err u.regs)
        u.mem) t :=
  call_here given user enters low pass fun entered => run (v.lower 112) t rfl entered

/-- A block that calls one function and then continues at `back`. -/
theorem dispatch_call (known : ∀ I m, j.extra I m → Dispatches j.p I m) (at_ : leaf op = off)
    (link : (btcdAMD64DispatchOpcodeBase + word back).toNat < 2 ^ 47)
    (go : ∀ (v : Visit) (s : State), v.op = op → AtBlock (j.under 8) v off s →
      Mapped btcdAMD64DispatchOpcodeBase btcdAMD64DispatchOpcode s.mem →
      CheckedArrives j.p s fun t =>
        Enters fn (btcdAMD64DispatchOpcodeBase + word back) (v.a.sp - word 104) v.g s.mem t ∧
          args j.pl.vm (record btcdAMD64OpcodesBase op) v.data t.regs)
    (leave : ∀ (sp g : Word) (s : State), Runs (btcdAMD64DispatchOpcodeBase + word back) sp g s →
      Linked j.p (fun _ => True) s.mem (btcdAMD64DispatchOpcodeBase, btcdAMD64DispatchOpcode) →
      CheckedArrives j.p s fun t => ∃ last n, Resumes last n ∧
        Runs (btcdAMD64DispatchOpcodeBase + word last) sp g t ∧ t.regs 0 = err s.regs ∧
        t.mem = s.mem)
    (run : Leaves j lib fn args op err) :
    Handles (j.under 112) lib btcdAMD64DispatchOpcodeBase dispatchArgs op := by
  refine dispatch_inline (j := j.under 8) known at_ fun v s same here => ?_
  subst same
  have code := (known _ _ here.given.extra).code
  refine .block (go v s rfl here code.2.2) fun t ⟨enters, pass⟩ => ?_
  have served := call_runs (j := j) here.given here.user enters link pass run
  refine served.bind fun u ⟨runs, done⟩ => ?_
  have later := (kept_code (k := 112) known here.given done).code
  refine Served.block (leave _ _ u runs ⟨later.1, later.2.1.mono fun _ _ => trivial, later.2.2⟩)
    fun w ⟨last, n, resumes, runs, rax, mem⟩ => .done ?_
  exact ⟨last, n, resumes, runs, by rw [rax, mem]; exact done⟩

end BtcLean.Impl.ISA.X86.Loop
