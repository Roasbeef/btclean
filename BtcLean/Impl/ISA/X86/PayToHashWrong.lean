import BtcLean.Impl.ISA.X86.ParseRejected
import BtcLean.Impl.ISA.X86.PayToHashWrongFrame

/-!
  # A call to checkScriptParses for a script that does not parse on x86-64

  The tokenizer stops at the first push without enough bytes. It joins a
  message from four strings and converts the error to an interface value. These
  two runtime calls are the only ones on the whole path. checkScriptParses
  returns the error to its caller.

  Checked claims:
  * If the script does not parse, then every run returns an error that is not
    nil.
  * It changes only the unused stack, two argument slots and the heap.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 storeLE DisjointRead Apart)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (InData PushFailure amdData word record)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {depth d cost fee : Nat} {I : Word → Prop}
  {start first m : Memory} {s u : State} {bytes : List UInt8} {n g x back : Word} {op : UInt8}
  {why : PushFailure} {L : Layout} {l : Fields} {post : State → Prop}

/-- The tokenizer joins the message and converts the error. The known words of
the frame lie above the parts that it uses. -/
theorem push_error (errors : Loop.ErrorCode p lib H d I start) (user : Canonical p)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)) (tables : Opcodes p I start)
    (deep : 8 + d ≤ depth) (tall : 104 ≤ L.frame) (above : ∀ q ∈ l, 104 ≤ q.1)
    (k : Kept p H L n g depth I start first l 0 m)
    (at_ : Enters btcdAMD64ConcatString4Base (Next.afterConcat why) n g m u)
    (args : Next.ConcatArgs m n x g 0 0 op why u.regs)
    (pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) (rich : fee ≤ H.room first)
    (go : ∀ t, Runs (Next.afterBox why) n g t →
      Kept p H L n g depth I start first l fee t.mem →
      Served p lib post t) : Served p lib post u := by
  obtain ⟨_, _, _, _, _, zero, a1, n1, a2, n2, a3, n3, a4, n4⟩ := args
  have fixed (o : Word) (fits : o.toNat + 8 ≤ 32) :
      readLE m (record btcdAMD64OpcodesBase op + o) 8 =
        readLE start (record btcdAMD64OpcodesBase op + o) 8 := by
    have := (opcode_row (tables.records.mono fun _ s => s.2) op).field o.toNat 8 fits
    exact k.frame.read (by simpa using this)
  rw [fixed 8 (by decide)] at a2
  rw [fixed 16 (by decide)] at n2
  obtain ⟨name, _, size⟩ := errors.names op
  have third : (u.regs 9).toNat ≤ 37 := by
    rw [n3]
    cases why <;> decide
  have total : Loop.fourSize u.regs ≤ 128 := by
    rw [Loop.fourSize, n1, n2, n4]
    change 7 + _ + _ + 13 ≤ 128
    omega
  have cost := pay _ total
  have high : 104 ≤ L.top := by unfold Layout.top; omega
  have avoid (rs : List (Nat × Nat)) (low : ∀ r ∈ rs, r.1 + r.2 ≤ 104) : Avoid l rs L.top :=
    fun q mem => ⟨k.inside q mem, fun r one =>
      ⟨(low r one).trans high, .inl ((low r one).trans (above q mem))⟩⟩
  refine Loop.join_call errors.joinsFour k at_ errors.joinFour deep
      (by cases why <;> decide +kernel)
    zero (by
      rw [a1, n1]
      exact InData.span (segment := amdData) (by unfold InData; decide +kernel) errors.data)
    (by rw [a2, n2]; exact name.span errors.data)
    (by
      rw [a3, n3]
      cases why <;> exact InData.span (segment := amdData) (by unfold InData; decide +kernel)
        errors.data)
    (by
      rw [a4, n4]
      exact InData.span (segment := amdData) (by unfold InData; decide +kernel) errors.data) rfl
    (by omega) (avoid _ (by simp)) (by omega) fun ⟨pc, r, f, m1, fs⟩ run k => ?_
  obtain rfl : pc = _ := run.pc
  have top : r 4 = n := run.stack
  dsimp only at k
  have place : r 4 + 80 = n + word 80 := by rw [top]; rfl
  have code := next.2.1.mono k.frame.off
  have away : DisjointRead (n + word 0) 104 btcdAMD64NextBase btcdAMD64Next.size :=
    k.frame.held.apart (off := 0) code (show 0 + 104 ≤ L.top by omega)
  refine .block (Next.checked_box r f m1 fs why next.1
    (by rw [top]; exact k.below user (by omega)) (by
      rw [place]
      exact k.grant user 80 24 (by omega))
    (next.now k.frame) (by rw [top]; rwa [show n + word 0 = n from BitVec.add_zero n] at away))
    fun v ⟨pc, mem, sp, _, thread, _, low, high, tag, arg, value⟩ => ?_
  have framed : Changes [(n + word 80, 24)] m1 (Tokenizer.errorValue m1 (r 4) (r 0) (r 3)) := by
    rw [← place]
    exact .framed (Tokenizer.error_framed _ _ _ _) (.head _)
  have k2 := k.wrote (rs := [(80, 24)]) (k := 0) framed (by omega)
    (fun w one => .inr ⟨(80, 24), .head _, by
      obtain rfl := List.mem_singleton.mp one
      exact .refl _⟩) (avoid _ (by simp)) (List.forall_mem_singleton.mpr (.inl (by omega)))
  have value' := Tokenizer.error_fields m1 (r 4) (r 0) (r 3)
  rw [place] at value'
  refine k2.box errors.boxes (ret := Next.afterBox why)
    ⟨⟨pc, sp.trans (by rw [top]), thread.trans run.thread, low.trans run.low, high.trans run.high⟩,
      by rw [mem, top]⟩ errors.box deep (by cases why <;> decide +kernel) errors.type
    (tag.trans (by decide +kernel)) (arg.trans place) (by omega) (by omega) value'
    (by omega) (avoid _ (by simp)) (by omega) fun t run k _ => go t run (k.weaken (by omega))

/-- The tokenizer returns the error to checkScriptParses, and this function
returns it to its caller. -/
theorem wrong_back (user : Canonical p) (tables : Opcodes p I start)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (access : Parse.CompleteAccess p (n + word 112) g x bytes) (canonical : back.toNat < 2 ^ 47)
    (k : Kept p H wrongLayout n g depth I start first (wrongWords n back) cost s.mem)
    (run : Runs (Next.afterBox why) n g s) :
    CheckedArrives p s fun t => Runs back (n + word 352) g t ∧ t.regs 0 ≠ 0 ∧
      Kept p H wrongLayout n g depth I start first [] cost t.mem := by
  obtain ⟨pc, r, f, m, fs⟩ := s
  obtain rfl : pc = _ := run.pc
  have top : r 4 = n := run.stack
  dsimp only at k
  have at_ : Next.frame (n + word 112) = n := by
    rw [Next.frame, word]
    bv_omega
  have tok : n + word 112 + 112 = n + word 224 := by simp only [word]; bv_omega
  have low : n + word 112 - 8 = n + word 104 := by simp only [word]; bv_omega
  have spot : n + 120 = n + word 120 := rfl
  have write := access.layout.write.field 112 88 (by decide)
  have gone := access.separate
  have flag := access.flag.storeField 112 88 (by decide)
  change UserSpan p.writable (n + word 112 + 112) 88 at write
  change DisjointRead (n + word 112 + 112) 88 _ _ at gone
  change DisjointRead (n + word 112 + 112) 88 _ _ at flag
  rw [tok] at write gone flag
  refine arrives_bind (Returns.arrives (Next.checked_publish_error r f m fs why (n + word 224)
    (btcdAMD64CheckScriptParsesBase + 328) (n + word 112) (readLE m (n + word 104) 8)
    (next.now k.frame) next.1 write gone (by rw [low]; exact k.get user 104 8 (by decide))
    (k.get user 112 8 (by decide)) (by decide +kernel)
    (by rw [low]; exact DisjointRead.atOffsets _ (by decide))
    (DisjointRead.atOffsets _ (by decide)) (top.trans at_.symm) (by rw [low])
    (k.holds (112, 8, _) (.tail _ (.head _)))
    (by rw [at_]; exact k.holds (120, 8, _) (.head _)) flag
    (by rw [at_]; exact k.get user 120 8 (by decide))
    (user.read (tables.barrier.mono fun _ h => h.1)) (tables.now k.frame).2))
    fun ⟨pc, r', f', m', fs'⟩ ⟨pc_, sp, _, thread, _, lo, hi, no, mem, err⟩ => ?_
  dsimp only at pc_ sp thread lo hi no mem err
  obtain rfl := pc_
  have k2 := k.wrote (rs := [(224, 88)]) (k := 0) (heap := m') (ws := [(n + word 224, 88)])
    (by rw [mem]; exact .framed (Tokenizer.setError_framed _ _ _ _) (.head _)) (by omega)
    (fun w one => .inr ⟨(224, 88), .head _, by
      obtain rfl := List.mem_singleton.mp one
      exact .refl _⟩) (by
        simp only [Avoid, wrongWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq]
        decide) (by decide)
  have link : readLE m' (n + word 112 + 232) 8 = back := by
    rw [show n + word 112 + 232 = n + word 344 by simp only [word]; bv_omega]
    exact k2.holds (344, 8, back) (.tail _ (.tail _ (.head _)))
  refine arrives_mono (Returns.arrives (Parse.returnError (f := f') (fs := fs') (obj := r 0)
    (parser.now k2.frame) access.layout sp no rfl link canonical (by rw [tok]; exact err)))
    fun t ⟨pc, sp', _, thread', _, lo', hi', tab, _, same⟩ => ?_
  refine ⟨⟨pc, sp'.trans (by simp only [word]; bv_omega), (thread'.trans thread).trans run.thread,
    (lo'.trans lo).trans run.low, (hi'.trans hi).trans run.high⟩, by rw [tab]; decide +kernel, ?_⟩
  rw [same]
  exact k2.forget nofun

/-- Every run on a script that does not parse returns an error. -/
theorem parse_wrong (errors : Loop.ErrorCode p lib H d I start)
    (enter : GoEnter p H depth 24 btcdAMD64CheckScriptParsesBase btcdAMD64CheckScriptParses I
      start s)
    (next : Linked p I start (btcdAMD64NextBase, btcdAMD64Next))
    (parser : Linked p I start (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses))
    (user : Canonical p) (tables : Opcodes p I start) (deep : 352 + d ≤ depth)
    (r0 : s.regs 0 = 0) (r1 : s.regs 1 = word bytes.length) (small : bytes.length < 2 ^ 31)
    (room : bytes.length ≤ (s.regs 7).toNat ∧ (s.regs 7).toNat < 2 ^ 63)
    (source : Source p H ⟨s.regs 4, depth, 24⟩ s.mem (s.regs 3) bytes.length)
    (stored : Stored (s.regs 3) bytes s.mem) (wrong : ¬Spend.Parses bytes)
    (pay : ∀ n ≤ 128, H.charge n + H.charge 24 ≤ fee) (rich : fee ≤ H.room s.mem) :
    Served p lib (fun t => Back s t ∧ t.regs 0 ≠ 0 ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 16)] fee s.mem t.mem) s := by
  obtain ⟨access, reach⟩ := wrong_reach (d := 8 + d) enter next parser user tables (by omega)
    (by omega) r0 r1 small room source stored wrong rfl
  refine .block reach fun u ⟨m, why, op, k, at_, args⟩ => ?_
  refine push_error errors user next tables le_rfl (by decide) (by
    simp only [wrongWords, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide) k at_ args pay rich fun t run k => ?_
  refine .block (wrong_back user tables next parser access enter.canonical k run)
    fun v ⟨run, bad, k⟩ => .done ⟨⟨run.pc, run.stack.trans ?_, run.thread, run.low, run.high⟩, bad,
      Kept.close enter k (by change 344 ≤ depth; omega)⟩
  simp only [word]
  bv_omega

end BtcLean.Impl.ISA.X86.PayToHash
