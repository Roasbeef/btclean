import BtcLean.Impl.ISA.X86.ExecutePositive

/-!
  # The first positive constant with a remaining x86-64 script

  The first handler and allocator need only the leading opcode.
  The number push preserves the cursor and the rest of the script
  through a single allocation.

  Checked claims:
  * A leading OP_1 through OP_16 in any bounded width-one script
    reaches the Step stack check with its encoded byte.
-/

namespace BtcLean.Impl.ISA.X86.Execute

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine

set_option maxRecDepth 32768

variable {p : Permissions} {live protect : Word → Prop} {m : Memory} {r : Nat → Word}
  {old fs vm pair script cap main alt ra : Word} {s : State}
  {respond : State → Option State} {f : Flags} {op : UInt8} {n : Nat} {tail : List UInt8}

/-- The first positive constant in a bounded width-one script
returns to Step with the encoded item through one allocation. -/
theorem firstNumberHead
    (ret : Returned p live respond old fs vm pair main alt r f m script 0 cap s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 14) (r 0) (op :: tail))
    (code : DispatchImages p live old m)
    (push : Loaded live old m btcdAMD64PushIntBase btcdAMD64PushInt
      (UserSpan p.executable btcdAMD64PushIntBase btcdAMD64PushInt.size))
    (support : StackSetup p live old m)
    (elem : Loaded live old m btcdAMD64ByteTypeBase btcdAMD64ByteType
      (UserSpan p.readable btcdAMD64ByteTypeBase btcdAMD64ByteType.size))
    (stack : r 4 = old + 200) (free : StackClear live old)
    (apart : ∀ vm pair t, ViaPair p live respond old fs vm pair r f m t →
      Clear old vm 440 ∧ Clear old pair 48)
    (frame : NumberStack p live old vm main) (regions : NumberLive live protect old vm main)
    (item : DisjointRead main 24 (child old) 440)
    (room : (readLE m (r 14 + 16) 8).toNat < (numberBase old + 120).toNat)
    (size : r 3 = word (op :: tail).length) (limit : (op :: tail).length ≤ 10000)
    (lo : 0 < n) (hi : n ≤ 16) (opcode : op.toNat = 80 + n)
    (ra : Word)
    (runtime : NumberRuntime p protect respond (numberBase old) fs (r 14) (invoke s ra)) :
    ∃ buf u, ViaNumber p protect respond (numberBase old) fs (r 14) buf (invoke s ra) u ∧
      AfterPositive p live protect m s.mem old fs vm main (r 5) ra (r 14) buf op n u := by
  obtain ⟨_, t, first, req⟩ := firstHandler ret env images ctx code stack free apart size
    (by simp) limit (by change op.toNat ≤ 96; omega) ra
  have clear := (objectsClear ret apart).1
  obtain ⟨_, _, _, _, success⟩ := ret
  obtain ⟨_, u, next, call, mem⟩ := Handler.numberAt (op := op) req success ctx code push
    support elem free frame room lo hi opcode
  obtain ⟨buf, v, path, pushed⟩ :=
    returnNumber (first.trans next) call mem success env push free clear frame regions runtime lo hi
  obtain ⟨_, w, run, _, last, done⟩ :=
    pushed.resume success code free clear frame regions item
      (region ctx.access.layout.read env.read) hi
  exact ⟨buf, w, path.append (run.tail last), done⟩

end BtcLean.Impl.ISA.X86.Execute
