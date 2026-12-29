SELECT b, addr FROM dsl_fd_domain
EXCEPT
SELECT b, addr FROM dsl_fd_domain WHERE k > 1
ORDER BY 1 NULLS LAST;
