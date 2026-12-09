%struct.In = type { ptr, ptr }
%struct.Out = type { ptr, %struct.In }
@g = global %struct.Out zeroinitializer
declare void @MAYALIAS(ptr, ptr)
define i32 @main() {
  %p = getelementptr inbounds %struct.Out, ptr @g, i32 0, i32 1
  %r = getelementptr inbounds %struct.In, ptr %p, i32 0, i32 1
  %s = getelementptr inbounds %struct.Out, ptr @g, i32 0, i32 1, i32 1
  call void @MAYALIAS(ptr %r, ptr %s)
  ret i32 0
}
